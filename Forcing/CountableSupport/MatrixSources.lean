import MatrixColor

/-! Sufficient conditions at the source rows for execution and ccc of the whole grid. -/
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

variable (M : Structure.{u}) in
/-- A name on row S originates in some row U below it. U can
depend on the coordinate and on S. Only U has to force σ-linkedness. -/
set_predicate Sources_d / sources_m (δ b X L) in M :=
  ⟪∀ S ∈ X, ∀ i j, j ∈ δ → Formula.satisfies_isSuccessor_iff(j,i) →
    ∀ A T t, Pick_d(S,i,A,T,t) → ∃ U H K B R, Cell_d(L,U,H,K) ∧ U ⊆ S ∧
      entry_sat_l(i,B,H) ∧ entry_sat_l(i,R,K) ∧ Named_d(B,R,b,A,T,t) ∧ colorCheck_sat_l(B,R,b,A,T)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Executed_d / executed_m (w b δ L) in M using I :=
  ⟪∀ S F G, Cell_d(L,S,F,G) → Loaded_d(δ,b,S,F,G) ∧ Chain_d(δ,b,S,F,G) ∧ AllCCC_d(w,F,G)⟫

/-- Discharge the forcing obligations in every row from local
source information, including for names of genuinely new iterands. -/
theoremₛ execute (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (mat : Grid_d pairs w b δ X L) (src : Sources_d M δ b X L) :
    Executed_d pairs w b δ L := by
  intro S F G cell
  obtain ⟨hs,it⟩ := (mat.2.2.1 S F G).mp cell
  have ps := (mat.2.1 S hs).1
  have certify i j (hj : M.mem j δ) (succ : M.SuccessorOf j i) D V A T t
      (hd : ent i D F) (hv : ent i V G) (pick : Pick_d M S i A T t) :
      Named_d M D V b A T t ∧ Forces_d M D V D chainBody (ord_env_l M A T) b := by
    obtain_dep ⟨U,H,K,B,R,c,us,hb,hr,h,color⟩ := src S hs i j hj succ A T t pick
    have sys := ((mat.2.2.1 U H K).mp c).2.1
    have lo := sys.stages i B R hb hr
    have hi := it.1.stages i D V hd hv
    have sub := mat.2.2.2 U S H K F G c cell us i ((sys.conditions.2.2 i).mpr ⟨B,hb⟩)
      B R D V hb hr hd hv
    exact ⟨(lift Z lo hi sub h).1,lift_ccc Z enum onto lo hi sub h color⟩
  have doAll := loaded Z hw ps it fun i j hj succ D V A T t hd hv pick =>
    (certify i j hj succ D V A T t hd hv pick).1
  have next : Chain_d M δ b S F G := fun i j hj succ D V A T t hd hv pick =>
    (certify i j hj succ D V A T t hd hv pick).2
  exact ⟨doAll,next,chain Z hw ps it next⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate SourceLaw_d / sourceLaw_m () in M using I, hE :=
  ⟪∀ w b δ X L, Formula.satisfies_isOmega_iff(w) → Grid_d(w,b,δ,X,L) →
    Sources_d(δ,b,X,L) → Executed_d(w,b,δ,L)⟫

noncomputable def sourceLaw : Sentence := ⟨sourceLaw_m,sourceLaw_m_freeClosed⟩

theoremₛ derives_sources : Derives ZFC sourceLaw := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (sourceLaw_sat_l I C.1 η).mpr fun _ _ _ _ _ => execute C enum onto

theoremₛ executed (hw : M.IsOmega w) (mat : Grid_d pairs w b δ X L) (src : Sources_d M δ b X L) :
    Executed_d pairs w b δ L := by
  have sat := FirstOrderSemantics.sound_l Z derives_sources
  rw [Structure.satisfiesSentence_iff] at sat
  exact (sourceLaw_sat_l pairs Z.1 (Definable.nilEnv w)).mp
    (sat (fun _ => w)) w b δ X L hw mat src

end Matrix
end InfinitaryCombinatorics.CountableSupport
