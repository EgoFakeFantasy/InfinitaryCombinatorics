import RandomRealizations
import MillerTraceData

/-! A uniform ground transformation of condition–table trials at intermediate rows. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable (M : Structure.{u}) in
set_predicate Input_d / input_m (w D Q z) in M :=
  ⟪∃ p ∈ D, ∃ H ∈ Q, ∃ l ∈ w, RandomTree.tag_sat_l(z,p,H,l)⟫

section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) (φ : UnarySchema 3)

set_predicate Shift_d / shift_m (ρ:assign[0] w b J a z y) in M using I, hE, φ :=
  ⟪∃ β C S D V Q U i Y, context_sat_l(a,β,C,S,D,V,Q,U,i,Y) ∧
    ∃ p H l, RandomTree.tag_sat_l(z,p,H,l) ∧
    ∃ m ∈ C, Formula.satisfies_isRestriction_iff(m,p,β) ∧
    ∃ T ∈ Q, insert_sat_l(J,l,H,U,T) ∧
    ∃ j K d v t, Formula.satisfies_isSuccessor_iff(j,l) ∧
      RandomCode.decisions_sat_l(w,C,S,K) ∧ context_sat_l(d,w,C,D,V,T,p,j,i,Y) ∧
      RandomTree.tag_sat_l(v,m,K,j) ∧ RandomTree.tag_sat_l(y,v,T,t) ∧
      Pledge_d(ρ,b,C,S,m,d,K,t)⟫

set_predicate ShiftMap_d / shiftMap_m (ρ:assign[0] w b J a c) in M using I, hE, φ :=
  ⟪∃ β C S D V Q U i Y, context_sat_l(a,β,C,S,D,V,Q,U,i,Y) ∧
    ∃ W f, kpair_sat_l(c,W,f) ∧ (∀ z, z ∈ W ↔ input_sat_l(w,D,Q,z)) ∧
    Formula.satisfies_isFunction_iff(f) ∧
    ∀ z ∈ W, ∃ y, entry_sat_l(z,y,f) ∧ Shift_d(ρ,w,b,J,a,z,y)⟫
end

/-- Every projected trial carries its realization name. The entire
map is selected before the generic, independently of the point x. -/
theoremₛ shift_map (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (hi : M.mem i w)
    (row : Row_stage_d M β C S b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs β C S D V) (bank : Stock_d M w D V Q)
    (dec : Decisions_d M w D V U) (denseY : Dense_set_d M D V D Y)
    (key : Context_d M a β C S D V Q U i Y) (J : M.Domain) :
    ∃ c, ShiftMap_d pairs aPlan (Definable.nilEnv b) w b J a c := by
  obtainₛ L,pr := ⟪D × Q⟫ using pairs
  obtainₛ W,rect := ⟪L × w⟫ using pairs
  have box z : M.mem z W ↔ Input_d M w D Q z := by
    refine ⟨fun hz => ?_,?_⟩
    · obtain_dep ⟨p,H,l,hp,hq,hl,code⟩ := RandomTree.triple Z pr rect hz
      exact ⟨p,hp,H,hq,l,hl,code⟩
    rintro ⟨p,hp,H,hq,l,hl,code⟩
    exact triple_mem Z pr rect hp hq hl code
  let η := ((((Definable.nilEnv b).push w).push b).push J).push a
  let ψ : BinarySchema 4 := {
    code := closedₛ[shift_m_freeClosed aPlan _ _ _ _ _ _ _ (fun a => Fin.elim0 a)
      rfl rfl rfl rfl rfl rfl] shift_m aPlan Fin.elim0
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law z y : ψ.denote η z y ↔ Shift_d pairs aPlan (Definable.nilEnv b) w b J a z y := by
    simp only [ψ,schema_eval]
    let ξ := (η.push z).push y
    refine (shift_sat_l pairs Z.1 aPlan ξ Fin.elim0
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 6).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun j => Fin.elim0 j),rfl⟩
    rw [eq]
    exact Iff.rfl
  obtain_dep ⟨f,sel⟩ := select_class Z ψ η _ law W (by
    intro z hz
    obtain_dep ⟨p,hp,H,hq,l,hl,code⟩ := (box z).mp hz
    obtain_dep ⟨m,hm,rest⟩ := link.restrict p hp
    obtain_dep ⟨T,good,mix⟩ := insert_column Z ((bank H).mp hq) dec J l
    obtain_dep ⟨j,succ,hj⟩ := hw.1.2 l hl
    obtain_dep ⟨d,data⟩ := code9 Z w C D V T p j i Y
    obtain_dep ⟨K,t,clean,plan⟩ := pledge Z enum onto hw hi hj row O link good denseY hp hm rest data
    obtain_dep ⟨v,vk⟩ := RandomTree.tag Z m K j
    obtain_dep ⟨y,yk⟩ := RandomTree.tag Z v T t
    exact ⟨y,β,C,S,D,V,Q,U,i,Y,key,p,H,l,code,m,hm,rest,T,(bank T).mpr good,mix,
      j,K,d,v,t,succ,clean,data,vk,yk,plan⟩)
  obtain_dep ⟨c,wf⟩ := pairs.total W f
  exact ⟨c,β,C,S,D,V,Q,U,i,Y,key,W,f,wf,box,sel.1,sel.2⟩

theoremₛ shift_selector (w b J P : M.Domain) :
    ∃ f, M.IsSetFunction pairs f ∧ ∀ a, M.mem a P →
      (∃ c, ShiftMap_d pairs aPlan (Definable.nilEnv b) w b J a c) →
        ∃ c, ent a c f ∧ ShiftMap_d pairs aPlan (Definable.nilEnv b) w b J a c := by
  let η := (((Definable.nilEnv b).push w).push b).push J
  let ψ : BinarySchema 3 := {
    code := closedₛ[shiftMap_m_freeClosed aPlan _ _ _ _ _ _ (fun a => Fin.elim0 a)
      rfl rfl rfl rfl rfl] shiftMap_m aPlan Fin.elim0
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law a c : ψ.denote η a c ↔ ShiftMap_d pairs aPlan (Definable.nilEnv b) w b J a c := by
    simp only [ψ,schema_eval]
    let ξ := (η.push a).push c
    refine (shiftMap_sat_l pairs Z.1 aPlan ξ Fin.elim0
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 5).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun j => Fin.elim0 j),rfl⟩
    rw [eq]
    exact Iff.rfl
  exact select_partial Z ψ η _ law P

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
