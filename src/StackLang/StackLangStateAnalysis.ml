(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(* This module performs a forward data flow analysis in order to determine
   what states may be stored inside the stack and in the [state] register at
   each program point where this register is defined.

   In StackLang, states are also known as tags.

   This information is then used to transform the program: dead branches in
   [ICaseTag] constructs are removed.

   One might expect that [ICaseTag] constructs with only one live branch can
   be eliminated. This is unfortunately not possible: that would require
   encoding the result of the data flow analysis into OCaml types, so that the
   OCaml type-checker can verify that the dead branches are indeed dead. *)

(* This analysis is very similar to the analysis performed in StackStates.
   However, there, the analysis is performed at the level of the LR(1)
   automaton, whereas here it is performed at the level of the StackLang code.
   The StackLang code may have been transformed and specialized in various
   ways already, so we may hope to obtain more precise results at this
   level. *)

open Printf
let length = Array.length
let push, pop, last, truncate = MArray.(push, pop, last, truncate)
let holds_state = Invariant.holds_state
open StackLang

(* -------------------------------------------------------------------------- *)

(* The [state] register. *)

let state =
  EmitStackLang.state

(* An abstract value is a set of tags. *)

type avalue =
  Tag.Set.t

let leq_join_ao ao1 ao2 : avalue option =
  Option.leq_join Tag.Set.union ao1 ao2

type env = {

  (* Which tags may be stored in the [state] register, if this register is
     currently defined. *)
  state: avalue option;

  (* Which tags may be stored in the known suffix of the stack.
     The length of this known suffix is pre-determined based on
     the StackLang type information stored in every StackLang block header. *)
  stack: avalue option array;

}

(* At an entry point, the [state] register is undefined, and the stack
   is empty. *)

let entry : env =
  { state = None; stack = [||] }

let print_ao ao =
  match ao with
  | None ->
      "None"
  | Some a ->
      let n = Tag.Set.cardinal a in
      sprintf "Some (#%d)" n

let print_stack stack =
  Misc.separated_list_to_string print_ao "; " (Array.to_list stack)

let print_env env =
  eprintf "{ state = %s; stack = [%s] }\n%!"
    (print_ao env.state)
    (print_stack env.stack)

module P = struct
  type property = env
  let leq_join env1 env2 =
    eprintf "Joining...\n";
    print_env env1;
    print_env env2;
    let state = leq_join_ao env1.state env2.state in
    let stack1, stack2 = env1.stack, env2.stack in
    assert (length stack1 = length stack2);
    assert (Array.for_all2 (fun ao1 ao2 -> (ao1 = None) = (ao2 = None)) stack1 stack2);
    let stack = MArray.leq_join leq_join_ao stack1 stack2 in
    if state == env2.state && stack == env2.stack then env2
    else { state; stack }
end

(* -------------------------------------------------------------------------- *)

(* The forward data flow analysis. *)

(* [eval env v] evaluates the StackLang value [v] in the environment [env],
   producing an abstract value. *)

let eval env (v : value) : avalue =
  match v with
  | VUnit ->
      assert false
  | VTag tag ->
      Tag.Set.singleton tag
  | VReg r ->
      assert (r = state);
      assert (env.state <> None);
      Option.force env.state

(* [exec jump env block] analyzes the block [block]. The function [jump] deals
   with jumps towards other blocks. The environment [env] represents our
   current knowledge. *)

let rec exec (jump : label -> env -> unit) env block =
  match block with

  | IPush (vs, cell, block) ->
      let ao =
        if holds_state cell then
          (* The state component is the first element of the list [vs]. *)
          Some (eval env (List.hd vs))
        else
          None
      in
      let env = { env with stack = push env.stack ao } in
      exec jump env block

  | IPop (ps, cell, block) ->
      assert (0 < length env.stack);
      let state =
        if holds_state cell then
          (* The state component is the first element of the list [ps]. *)
          let p = List.hd ps in
          assert (p = PReg state);
          last env.stack
        else
          env.state
      in
      let stack = pop env.stack in
      let env = { state; stack } in
      exec jump env block

  | IDef (bs, block) when Bindings.mem state bs ->
      (* In an assignment [DEF state <- v], the right-hand side [v] is
         always an immediate tag [VTag _]. So, the call [eval env v]
         must succeed. *)
      let v = Bindings.apply bs (VReg state) in
      let a = eval env v in
      let env = { env with state = Some a } in
      exec jump env block

  | IJump label ->
      eprintf "Jumping to %s: " (Label.export label);
      print_env env;
      jump label env

  (* We do not treat [ICaseTag] in a special way. This means that we do
     not take advantage of this instruction to refine our information
     about the [state] register. TODO check that this is reasonable *)

  | IPeek _
  | IDef _
  | IPrim _
  | ITrace _
  | IComment _
  | IDead _
  | IStop _
  | IReturn _
  | ICaseTag _
  | ICaseToken _
    ->
      (* TODO assert [state] not in written registers *)
      Block.iter (exec jump env) block

(* The main analysis function. *)

let analyze program : label -> env option =
  let module G = struct
    type variable = label
    type property = env
    let foreach_root jump =
      program.entry |> StringMap.iter @@ fun _name label ->
        jump label entry
    let foreach_successor label env jump =
      let jump target env =
        let height = Invariant.length (lookup program target).block_type.StackLang.stack in
        eprintf "Jumping from %s to %s: current height %d, expected height %d.\n"
          (Label.export label)
          (Label.export target)
          (length env.stack) height;
        if length env.stack > height then
          eprintf "Truncating stack from %d down to %d.\n"
            (length env.stack) height;
        eprintf "\n";
        let env = { env with stack = truncate height env.stack } in
        jump target env
      in
      let block = (lookup program label).block in
      eprintf "Examining %s...\n" (Label.export label);
      exec jump env block
  end in
  let module D = Fix.DataFlow.ForHashedType(Label)(P)(G) in
  Time.tick "StackLang: static analysis of the current state";
  D.solution
