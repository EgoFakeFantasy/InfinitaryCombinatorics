import InfinitaryCombinatorics.PCF.EligibleTopLaw
import InfinitaryCombinatorics.PCF.ScaleReflection
import InfinitaryCombinatorics.PCF.ContinuousCuts
import InfinitaryCombinatorics.PCF.FiniteNormalCover

/-!
# Normal bounds for the heights of reflected products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
/-- Relative heights preserved by true cofinality over normal ideals.
The ideal is arbitrary, not required to be saturated or prime. -/
structure NormalHeight (F : Cardinal.{u} → Cardinal.{u}) : Prop where
  grows : ∀ μ, μ ≤ F μ
  bound : ∀ {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}} {K : Ideal (Point δ)},
    δ.IsRegular → ℵ₀ < δ → δ < μ → μ.IsSingular →
    (∀ i, k i < μ) → ContinuousBelow k →
    (∀ i, (b i).IsRegular) → (∀ i, b i < μ) → K.IsProper → IsNormalIdeal K →
    (∀ ρ < μ, K.Eventually fun i => ρ < b i) →
    (K.Eventually fun i => b i ≤ F (k i)) →
    τ.IsRegular → HasTrueCofinality (frame b K) (length τ) → τ ≤ F μ

theorem NormalHeight.base : NormalHeight (fun x : Cardinal.{u} => x) := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro δ μ τ k b K hd hu hl hm hk hc hr hb hj hn he hw ht h
  exact IsNormalIdeal.tcf_le_finStep (n := 0) hd hu hl hm hk hc hr hb hj hn he hw ht h

/-- If the proposed successor cap fails, represent the cap itself on
the very same ideal. The different true values force strict pointwise
disagreement almost everywhere, not just on a positive set. -/
theorem NormalHeight.succ (hF : NormalHeight F) :
    NormalHeight (fun x => Order.succ (F x)) := by
  refine ⟨fun x => (hF.grows x).trans (Order.le_succ _),?_⟩
  intro δ μ τ k b K hd hu hl hm hk hc hr hb hj hn he hw ht h
  by_contra! hlt
  have hreg := isRegular_succ (hm.aleph0_le.trans (hF.grows μ))
  have hs : #(Point δ) < μ := (mk_ord_toType _).trans_lt hl
  obtain ⟨a,ha,hle,htend,hval⟩ := OrdinalProduct.profile_of_directed hm hs hr hb hj he
    hreg ((hF.grows μ).trans_lt (Order.lt_succ _)) (directed_of_tcf hr ht h hlt.le)
  have hne := tcf_disagreement ha hr hreg ht hlt.ne hval h
  have hw' : K.Eventually fun i => a i ≤ F (k i) :=
    K.eventually_mono (K.eventually_and hw hne) fun i p =>
      Order.lt_succ_iff.mp (((hle i).lt_of_ne p.2).trans_le p.1)
  exact (Order.lt_succ _).not_ge (hF.bound hd hu hl hm hk hc ha
    (fun i => (hle i).trans_lt (hb i)) hj hn htend hw' hreg hval)

end InfinitaryCombinatorics.PCF
