import MatrixCH

/-! Object-theory construction, generic extension, and consistency for the Cohen matrix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
variable (τ : Sentence)

@[local simp] private theorem closed_sentence (σ : Sentence) : σ.formula.FreeClosed :=
  σ.freeClosed

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Build_d / build_m () bound in M using I, hE :=
  ⟪∀ w k γ Y, groundCH_sat_l(w,k,γ,Y) →
    ∃ P Q r b δ A T t W X L F G D V, cohen_sat_l(w,P,Q) ∧ top_sat_l(P,Q,r) ∧
      Formula.satisfies_isSuccessor_iff(δ,γ) ∧ check_sat_l(b,P,A) ∧ check_sat_l(b,Q,T) ∧
      check_sat_l(b,r,t) ∧ Constant_d(W,γ,A,T,t) ∧ Formula.satisfies_isPowerSet_iff(X,W) ∧
      Grid_d(w,b,δ,X,L) ∧ Executed_d(w,b,δ,L) ∧ Cell_d(L,W,F,G) ∧ entry_sat_l(γ,D,F) ∧
      entry_sat_l(γ,V,G) ∧ row_stage_sat_l(γ,D,V,b) ∧ ccc_sat_l(w,D,V,D) ∧
      force_all_anchor_sat_l[⟨τ.formula,τ.freeClosed⟩] (rowₛ[],D,V,D)⟫

noncomputable def cohenBuild : Sentence := ⟨build_m τ,build_m_freeClosed _⟩

/-- A consumer may strengthen the final sentence with any
consequence of the single matrix calculation. -/
theoremₛ derives_cohen_build (read : ∀ {N : Structure.{0}} (z : N.Models ZFC),
    Two_d (pairing z) → ∀ η : Env N 0, Formula.satisfies η τ.formula) :
    Derives ZFC (cohenBuild τ) := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (build_sat_l τ (pairing C) C.1 η).mpr
  intro w k γ Y ground
  rcases cohen_box C γ ground.2.2.1.1 with
    ⟨m,P,Q,r,b,δ,A,T,t,W,X,L,F,G,D,V,spec,top,s,cy,box,_⟩
  have eq := C.1.eq_of_same_members m w (fun x =>
    ⟨box.omega.2 w ground.1.1 x,ground.1.2 m box.omega.1 x⟩)
  subst m
  have row := Box.row C box
  refine ⟨P,Q,r,b,δ,A,T,t,W,X,L,F,G,D,V,spec,top,s,box.ca,box.ct,cy,
    box.schedule,box.power,box.matrix,box.exec,box.top,box.hd,box.hv,row,Box.ccc C box,?_⟩
  intro p hp ne
  apply forces_countable_l row.order (ZFC.models_zf_l C) enum onto τ.formula τ.freeClosed _
    (fun i => Fin.elim0 i) hp ne
  intro H gen _ ξ _
  have ez := preserves_zfc_l row.order C gen
  exact read ez (terminal C ground box spec gen ez) ξ

theoremₛ derives_cohen_two : Derives ZFC (cohenBuild two) :=
  derives_cohen_build two fun z h η => (two_sat_l (pairing z) z.1 η).mpr h

/-- Consume the *proved construction* in the CH ground and
realize the requested sentence using its actual terminal row. -/
theoremₛ model_of_build {σ : Sentence} (proof : Derives ZFC (cohenBuild σ)) :
    ∃ N : Structure.{1}, N.Models (Values.withSentence σ) := by
  obtain_dep ⟨N,z,⟨enum,onto⟩,w,k,γ,Y,ground⟩ := ch_ground
  have sat := FirstOrderSemantics.sound_l z proof
  rw [Structure.satisfiesSentence_iff] at sat
  rcases (build_sat_l σ (pairing z) z.1 (Definable.nilEnv w)).mp (sat (fun _ => w)) w k γ Y ground with
    ⟨_,_,_,b,_,_,_,_,_,_,_,_,_,D,V,_,_,_,_,_,_,_,_,_,_,_,_,_,row,_,forced⟩
  have zh := ZFC.models_zf_l z
  have ne := nz z row.base
  obtain_dep ⟨H,gen,hb⟩ := internal_generic_l row.order enum onto row.base ne
  have ez := preserves_zfc_l row.order z gen
  refine ⟨extension_l N zh D V D H,ez.1,fun s hs => ?_⟩
  rcases hs with h | eq
  · exact ez.2 s h
  subst s
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (forcing_closed_truth_l zh row.order gen σ.formula σ.freeClosed
    (Definable.nilEnv D) ⟨Fin.elim0,f⟩ (fun i => Fin.elim0 i)).mp ⟨b,hb,forced b row.base ne⟩

theoremₛ cohen_two_consistent : Consistent (Values.withSentence two) := by
  obtain_dep ⟨_,h⟩ := model_of_build derives_cohen_two
  exact FirstOrderSemantics.consistent_l h

end Matrix
end InfinitaryCombinatorics.CountableSupport
