import Formalizations.UniversalNull.ConditionalDigit
import Formalizations.UniversalNull.ForcedDisintegration

/-! The usual independence equation for a probability implies the
conditional approximation required by disintegration. -/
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
set_predicate Factor_d / factor_m (w B z L A R f x r) in M using K₀ :=
  ⟪unitReal_sat_l(w,r) ∧ ∀ Y ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(Y,z) →
    ∀ y d s t, entry_sat_l(Y,y,L) → BooleanZF.meet_sat_d(A,R,x,y,d) →
      entry_sat_l(y,s,f) → entry_sat_l(d,t,f) → productValue_sat_l(w,r,s,t)⟫

variable {hw : M.IsOmega w} in
theoremₛ slice_interval (n k : Mesh Z hw) (fd : fin D) (sl : Slice_d M F x D X)
    (h : CountCell_d pairs F x n.val k.val D) :
    k*size Z hw fd ≤ n*size Z hw (slice_fin Z fd sl) ∧
    n*size Z hw (slice_fin Z fd sl) ≤ (k+1)*size Z hw fd := by
  obtain ⟨Y,sy,cell⟩ := h
  have eq := slice_unique Z sy sl
  subst Y
  exact ((within_iff n k fd _ (slice_sub sl)).mp (within Z hw n.mem cell)).2

theoremₛ balanced_on_base (hw : M.IsOmega w) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (total : ∀ a, M.mem a A → ∃ s, ent a s f)
    (real : ∀ a s, ent a s f → UnitReal_d pairs w s)
    (live : ∀ Y y s, Y ≠ z → ent Y y L → ent y s f → NonzeroValue_d M s)
    (lim : ∀ x r, ent x r f → Limit_d pairs w H F x r)
    (hx : M.mem x A) (fact : Factor_d pairs w B z L A R f x r) :
    Balanced_d pairs w B z L H F x r := by
  refine ⟨fact.1,?_⟩
  intro Y yb nz y yy m hm k mk
  have ya := emb.function.output_mem_of_pairMember yy
  obtain ⟨d,md⟩ := big.meet _ _ hx ya
  obtain ⟨s,ys⟩ := total y ya
  obtain ⟨t,dt⟩ := total d md.1
  have hs := real _ _ ys
  have ht := real _ _ dt
  have pos := live Y y s nz yy ys
  obtain ⟨c,mult⟩ := (product_iff (Z := Z) fact.1 hs ht hw).mp
    (fact.2 Y yb nz y d s t yy md ys dt)
  let n : Mesh Z hw := ⟨m,hm⟩
  obtain ⟨p,hp,large⟩ := big_digit hs pos (n+c*n+n+1)
  obtain ⟨V,vh,cy⟩ := (lim _ _ ys).2 _ _ (digit_entry hs p)
  obtain ⟨W,wh,cd⟩ := (lim _ _ dt).2 _ _ (digit_entry ht p)
  obtain ⟨E,eh,ev,ew⟩ := tr.2.1.2.2.2 _ _ vh wh
  refine ⟨E,eh,?_⟩
  intro D de T st _ U su i hi band
  obtain ⟨dj,fd,inh⟩ := tr.1 D (tr.2.1.1 _ eh _ de)
  obtain ⟨Q,sd⟩ := slice_exists Z F d D
  have eq := slice_unique Z su (meet_slice Z pan hx ya md dj st sd)
  subst U
  let l : Mesh Z hw := ⟨i,hi⟩
  have b := (within_iff n l (slice_fin Z fd st) (slice_fin Z fd sd) (slice_sub su)).mp band
  have close := factor_digit fact.1 ((size_pos (Z := Z) (hw := hw) fd).mpr inh) hp (digit_le hs p) b.1
    (slice_interval Z p (digit hs p) fd st (cy D (ev D de)))
    (slice_interval Z p (digit ht p) fd sd (cd D (ew D de))) b.2 (mult p) large
  rw [← digit_at fact.1 (n := n) mk]
  exact ⟨(three_iff Z _ l).mpr close.1,(three_iff Z l _).mpr close.2⟩

theoremₛ balanced_of_factor (hw : M.IsOmega w) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y Y' y, ent Y y L → ent Y' y L → Y = Y')
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (pr : Probability_d pairs w A R o f)
    (lim : ∀ x r, ent x r f → Limit_d pairs w H F x r)
    (hx : M.mem x A) (fact : Factor_d pairs w B z L A R f x r) :
    Balanced_d pairs w B z L H F x r := by
  obtain ⟨_,_,ff⟩ := pr.1
  exact balanced_on_base Z hw big emb pan tr (fun a ha => by
    obtain ⟨s,_,as'⟩ := ff.2.2 _ ha
    exact ⟨s,as'⟩) (fun _ _ ys => (pr.2.1 _ _ ys).1) (fun _ _ _ nz yy ys =>
      (pr.2.1 _ _ ys).2.2.2 (fun e => nz (mono _ _ _ (e ▸ yy) emb.zero))) lim hx fact

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
