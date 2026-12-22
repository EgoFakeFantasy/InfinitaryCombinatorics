import Formalizations.UniversalNull.FactorTrials
import Formalizations.UniversalNull.DenseProbability

/-! Formulate the exhaustion hypothesis on the marginal probability
itself. Any representation of an extension satisfies the trial version. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Exhaustive_d / exhaustive_m (w B S z g) in M using K₀ :=
  ⟪∀ W ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(W,z) →
    ∀ E, E ⊆ B → (∀ X ∈ E, entry_sat_l(X,W,S)) →
    (∀ P ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(P,z) → entry_sat_l(P,W,S) →
      ∃ X ∈ E, ¬ Formula.satisfies_extensionalEq_iff_eq(X,z) ∧ entry_sat_l(X,P,S)) →
    (∀ X ∈ E, ∀ Y ∈ E, BooleanZF.meet_sat_d(B,S,X,Y,z) →
      ∀ T, BooleanZF.join_sat_d(B,S,X,Y,T) → T ∈ E) →
    ∀ n ∈ w, ∃ X ∈ E, ∃ Y ∈ B, BooleanZF.meet_sat_d(B,S,X,Y,z) ∧
      BooleanZF.join_sat_d(B,S,X,Y,W) ∧
      ∀ r k, entry_sat_l(Y,r,g) → entry_sat_l(n,k,r) → ∀ i, i ∉ k⟫

variable (hw : M.IsOmega w)

include hw in
theoremₛ rare_of_digit (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (lim : Limit_d pairs w H F y s)
    (hs : UnitReal_d pairs w s) (n : Mesh Z hw) (small : digit hs (n+n+n) ≤ 1) :
    ¬ Frequent_d pairs H F n.val y := by
  rintro ⟨W,wh,freq⟩
  obtain ⟨V,vh,ok⟩ := lim.2 _ _ (digit_entry hs (n+n+n))
  obtain ⟨D,di,dw,dv⟩ := common_trial ultra wh vh
  obtain ⟨_,fd,inh⟩ := tr.1 _ di
  obtain ⟨Y,sy⟩ := slice_exists Z F y D
  have high := (rate_iff Z n fd).mp (freq D dw)
  rw [votes_eq Z hw fd sy] at high
  have low := (slice_interval Z (n+n+n) (digit hs (n+n+n)) fd sy (ok D dv)).2
  have hd := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  let d := size Z hw fd
  apply (grows (d+d) hd).not_ge
  calc
    _ ≤ _ := add_le_add (add_le_add high high) high
    _ = (n+n+n)*size Z hw (slice_fin Z fd sy) := by rw [add_mul,add_mul]
    _ ≤ _ := low
    _ ≤ (1+1)*d := mul_le_mul_of_nonneg_right (add_le_add_left small 1) hd.le
    _ = _ := by rw [add_mul,one_mul]

include hw in
theoremₛ exhaust_of_restriction (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (margin : ∀ Y y r, ent Y y L → ent Y r g → ∃ t, UnitReal_d pairs w t ∧
      Limit_d pairs w H F y t ∧ ValueLE_d M t r) :
    Exhaust_d pairs w B S z L H F := by
  obtain ⟨_,_,gg⟩ := pg.1
  intro W wb nz E eb below dense closed m hm
  let n : Mesh Z hw := ⟨m,hm⟩
  obtain ⟨X,xe,Y,yb,dis,add,tiny⟩ := exh _ wb nz _ eb below dense closed _ (n+n+n).mem
  refine ⟨X,xe,Y,yb,dis,add,?_⟩
  intro y yy
  obtain ⟨r,_,yr⟩ := gg.2.2 _ yb
  obtain ⟨t,ht,lim,le⟩ := margin _ _ _ yy yr
  have hr := (pg.2.1 _ _ yr).1
  apply rare_of_digit Z hw tr ultra lim ht n
  have bd := (value_le ht hr).mp le (n+n+n)
  have eq : digit hr (n+n+n) = 0 :=
    Mesh.ext (Z.1.eq_of_same_members _ _ fun i =>
      ⟨fun a => (tiny r _ yr (digit_entry hr (n+n+n)) i a).elim,fun a => (Mesh.empty i a).elim⟩)
  rwa [eq,zero_add] at bd

include hw in
theoremₛ exhaust_of_marginal (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (pf : Probability_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (rep : Represents_d pairs w A R o f J I H F h) :
    Exhaust_d pairs w B S z L H F := by
  obtain ⟨_,_,ff⟩ := pf.1
  obtain ⟨_,tr,ultra,_,ph,lim,matchV⟩ := rep
  obtain ⟨_,_,fh⟩ := ph.1
  apply exhaust_of_restriction Z hw pg exh emb tr ultra
  intro Y y r yy yr
  have ya := emb.function.output_mem_of_pairMember yy
  obtain ⟨s,_,ys⟩ := ff.2.2 _ ya
  obtain ⟨t,_,yt⟩ := fh.2.2 _ ya
  have hr := (pg.2.1 _ _ yr).1
  have ht := (ph.2.1 _ _ yt).1
  have le := value_trans Z ht (pf.2.1 _ _ ys).1 hr (matchV _ _ _ ys yt).2
    (margin _ _ _ _ yy yr ys).2 hw
  exact ⟨t,ht,lim _ _ yt,le⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
