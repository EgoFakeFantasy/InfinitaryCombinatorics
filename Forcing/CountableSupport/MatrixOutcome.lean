import MatrixCardinality
import MatrixForces

/-! The exact cardinal computation in the object language. -/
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
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Outcome_d / outcome_m (γ α) in M using I :=
  ⟪∃ w Y, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isInfiniteCardinal_iff(w,γ) ∧
    Formula.satisfies_isPowerSet_iff(Y,w) ∧ Formula.satisfies_isCardinalOf_iff(α,Y) ∧
    Witness_d(w,γ)⟫

noncomputable def outcomeBody : Formula 1 2 := outcome_m .newest (.bound 1)
theorem outcomeClosed : outcomeBody.FreeClosed := outcome_m_freeClosed _ _ rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] outcomeClosed in
set_predicate OutcomeCheck_d / outcomeCheck_m (B R b A T) in M
    using (2 : Nat), outcomeBody, outcomeClosed satisfies outcomeCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[A,T],B,R,B,b,T)⟫

theoremₛ outcomeCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (B R b A T : Term n) :
    Formula.satisfies ρ (outcomeCheck_m B R b A T) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) outcomeBody
        (ord_env_l M (A.eval ρ) (T.eval ρ)) (b.eval ρ) := by
  simp only [outcomeCheck_read_l M hE,OutcomeCheck_d]
  apply forces_env_l hE outcomeBody outcomeClosed
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))


theoremₛ forces_outcome (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (box : Box pairs w b δ γ W X L F G D V P Q A T t) (book : Free_d M w P Q E)
    (inf : M.IsInfiniteCardinal pairs w γ) (size : card P γ)
    (space : M.IsFunctionSpace pairs S w γ) (count : M.IsCardinalOf pairs α S)
    (cg : Check_d M b γ c) (ca : Check_d M b α d) :
    Forces_d M D V D outcomeBody (ord_env_l M c d) b := by
  have row := Box.row Z box
  apply force_checked Z enum onto row outcomeBody outcomeClosed cg ca
  intro H gen gb N e chk full inj
  have C₀ := preserves_zfc_l row.order Z gen
  have zn := ZFC.models_zf_l C₀
  let I := kpair_interpretation_l N C₀.1 (KP.exists_pair (ZF.modelsKP zn))
  obtain_dep ⟨Y,power⟩ := ZF.exists_powerSet zn (e w)
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP zn) box.omega
  have wits := witness Z box gen e chk full inj C₀ inf.1.1 book
  have big := ccc_infinite_cardinal_l row.order Z gen box.omega (Box.ccc Z box) inf gb e inj full chk
  exact (outcome_sat_l I C₀.1 (ord_env_l N (e γ) (e α)) .newest (.bound 1)).mpr
    ⟨e w,Y,nat,big,power,
      continuum Z box gen e chk full inj C₀ gb nat inf size space count wits power,wits⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CohenCardinal_d / cohenCardinal_m () in M using I, hE :=
  ⟪∀ γ, Formula.satisfies_isOrdinal_iff(γ) →
    ∃ w P Q r b δ A T t W X L F G D V, Formula.satisfies_isOmega_iff(w) ∧
      cohen_sat_l(w,P,Q) ∧ top_sat_l(P,Q,r) ∧ Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      check_sat_l(b,P,A) ∧ check_sat_l(b,Q,T) ∧ check_sat_l(b,r,t) ∧ Constant_d(W,γ,A,T,t) ∧
      Formula.satisfies_isPowerSet_iff(X,W) ∧ Grid_d(w,b,δ,X,L) ∧ Executed_d(w,b,δ,L) ∧
      SupportsMaps_d(w,b,W,L) ∧ Axes_d(b,W,L) ∧ Cell_d(L,W,F,G) ∧
      entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,G) ∧ ccc_sat_l(w,D,V,D) ∧
      ∀ S α c d, Formula.satisfies_isInfiniteCardinal_iff(w,γ) →
        Formula.satisfies_isFunctionSpace_iff(S,w,γ) → Formula.satisfies_isCardinalOf_iff(α,S) →
        check_sat_l(b,γ,c) → check_sat_l(b,α,d) → outcomeCheck_sat_l(D,V,b,c,d)⟫

noncomputable def cohenCardinal : Sentence := ⟨cohenCardinal_m,cohenCardinal_m_freeClosed⟩

/-- The ordinal construction is independent of the choice of
ground function space and its cardinal representative. -/
theoremₛ derives_cohen_cardinal : Derives ZFC cohenCardinal := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (cohenCardinal_sat_l I C.1 η).mpr
  intro γ og
  rcases cohen_box C γ og with
    ⟨w,P,Q,r,b,δ,A,T,t,W,X,L,F,G,D,V,spec,top,s,cy,box,supp,axes⟩
  obtain_dep ⟨E,free⟩ := letter_book C box.omega spec
  refine ⟨w,P,Q,r,b,δ,A,T,t,W,X,L,F,G,D,V,box.omega,spec,top,s,box.ca,box.ct,cy,
    box.schedule,box.power,box.matrix,box.exec,supp,axes,box.top,box.hd,box.hv,Box.ccc C box,
    ?_⟩
  intro S α c d inf space count cg ca
  obtain_dep ⟨i,hi⟩ := cohen_countable C box.omega spec
  obtain_dep ⟨u,hu⟩ := inf.2
  exact forces_outcome C enum onto box free inf (ZF.exists_compositionInjection
    (ZFC.models_zf_l C) I hi hu) space count cg ca

end Matrix
end InfinitaryCombinatorics.CountableSupport
