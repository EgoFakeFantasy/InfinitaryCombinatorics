import Formalizations.UniversalNull.ApproachPrice
import Formalizations.UniversalNull.SectionJoin
import Formalizations.UniversalNull.PriceAgreement
import Formalizations.UniversalNull.TruthDigits

/-! Use an eventual two-unit bound so the family of good regions is directed without accumulating rounding error on finite joins. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open RandomInput Compression
variable (truth : TruthDigits_d M w D R b t A B T)
    (ct : ContinuousName Z ord w b A E t)
    (sub : M.MemberSubset I A) (dir : Rising_d M I E)
    (sup : Bsup_d pairs A E I x) (inh : ∃ y, M.mem y I)

section
variable (M : Structure.{u})
set_predicate TwoUnits_d / twoUnits_m (w k l) in M :=
  ⟪∃ j ∈ w, (∀ i ∈ k, i ∈ j ∨ Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧
    ∀ i ∈ j, i ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(i,l)⟫

set_predicate AccurateBelow_d / accurateBelow_m (w B T x y n U) in M :=
  ⟪∀ k ∈ w, ∀ l ∈ w, ∀ X ∈ B, ∀ Y ∈ B, Pricing.mark_sat_l(T,x,n,k,X) →
    Pricing.mark_sat_l(T,y,n,l,Y) → (∃ p ∈ U, p ∈ X ∧ p ∈ Y) → TwoUnits_d(w,k,l)⟫

set_predicate TailAccuracy_d / tailAccuracy_m (w B T I E x n U) in M :=
  ⟪∃ y ∈ I, ∀ d ∈ I, entry_sat_l(y,d,E) → AccurateBelow_d(w,B,T,x,d,n,U)⟫
end

include Z ord reg in
theoremₛ accurate_join (ha : M.mem a B) (hb : M.mem b B)
    (join : Join_d pairs B S a b c) (first : AccurateBelow_d M w B T x y m a)
    (second : AccurateBelow_d M w B T x y m b) : AccurateBelow_d M w B T x y m c := by
  rintro k hk l hl X hx Y hy mx my ⟨p,pc,px,py⟩
  obtainₛ U,un := ⟪a ∪ b⟫
  have hp := ((reg.1 _).mp hx).1 _ px
  obtain ⟨q,qp,qu⟩ := join_dense Z ord reg ha hb join un p pc p (below_refl_l ord hp.1 hp.2)
  have qx := ((reg.1 _).mp hx).2.1 _ _ hp.1 qp px
  have qy := ((reg.1 _).mp hy).2.1 _ _ hp.1 qp py
  rcases (un q).mp qu with qa|qb
  · exact first k hk l hl X hx Y hy mx my ⟨q,qa,qx,qy⟩
  exact second k hk l hl X hx Y hy mx my ⟨q,qb,qx,qy⟩

include ord reg alg ba sub dir in
theoremₛ accurate_family (dense : ∀ p, M.mem p D →
      ∃ q, Below_d M D R D q p ∧ ∃ U, M.mem U B ∧ M.mem q U ∧ TailAccuracy_d M w B T I E x m U) :
    ∃ J, M.MemberSubset J B ∧ Rising_d M J S ∧ Bsup_d pairs B S J D ∧
      ∀ U, M.mem U J → TailAccuracy_d M w B T I E x m U := by
  obtainₛ J,cut := ⟪U ∈ B | tailAccuracy_sat_l(w,B,T,I,E,x,m,U)⟫
  have hd : M.mem D B := (reg.1 _).mpr
    ⟨fun _ h => ⟨h,proper Z h⟩,fun _ _ _ h _ => h.1,fun _ h _ _ => h⟩
  refine ⟨J,fun _ h => ((cut _).mp h).1,?_,⟨hd,?_,?_⟩,fun _ h => ((cut _).mp h).2⟩
  · intro a ha b hb
    obtain_dep ⟨ab,y,hy,py⟩ := (cut _).mp ha
    obtain_dep ⟨bb,v,hv,pv⟩ := (cut _).mp hb
    obtain_dep ⟨d,di,yd,vd⟩ := dir y hy v hv
    obtain_dep ⟨c,join⟩ := binary_join Z alg ab bb
    refine ⟨c,(cut _).mpr ⟨join.1,d,di,?_⟩,(join.2 c join.1).mp (alg.order.refl _ join.1)⟩
    intro f fi df
    exact accurate_join Z ord reg ab bb join
      (py _ fi (ba.order.trans _ _ _ (sub _ hy) (sub _ di) (sub _ fi) yd df))
      (pv _ fi (ba.order.trans _ _ _ (sub _ hv) (sub _ di) (sub _ fi) vd df))
  · intro a ha
    have ab := ((cut _).mp ha).1
    exact (reg.2.2 _ _).mpr ⟨ab,hd,fun _ h => (((reg.1 _).mp ab).1 _ h).1⟩
  intro a ha high
  refine (reg.2.2 _ _).mpr ⟨hd,ha,?_⟩
  intro p hp
  apply ((reg.1 _).mp ha).2.2 _ hp (proper Z hp)
  intro q qp
  obtain_dep ⟨v,vq,U,ub,vu,ok⟩ := dense q qp.1
  exact ⟨v,vq,((reg.2.2 _ _).mp (high U ((cut U).mpr ⟨ub,ok⟩))).2.2 _ vu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
