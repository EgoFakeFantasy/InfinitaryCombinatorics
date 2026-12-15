import InfinitaryCombinatorics.PCF.TailPrefixTests

/-!
# Choose simultaneous witnesses on all active prefixes
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
structure RelayTable (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ))
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop where
  ultra : ∀ j, (V j).IsUltrafilterDual
  value : ∀ j, HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length (b j))
  active : ∀ j ∈ relaySites k μ G E Q, PrefixRelay k μ G E Q j (V j) (b j)

theorem exists_relay_table (hk : ∀ j, ℵ₀ ≤ k j) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q : Set (Point δ)) :
    ∃ V b, RelayTable k μ G E Q V b := by
  have hw (j) : ∃ W : Ideal (Point δ), ∃ τ, W.IsUltrafilterDual ∧
      HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
      (j ∈ relaySites k μ G E Q → PrefixRelay k μ G E Q j W τ) := by
    by_cases hx : j ∈ relaySites k μ G E Q
    · obtain ⟨W,τ,hτ⟩ := hx
      exact ⟨W,τ,hτ.cut.ultra,hτ.value,fun _ => hτ⟩
    exact ⟨Ideal.excludePoint j,_,Ideal.excludePoint_isUltrafilterDual _,
      principal_tcf (a := horizontalRow k 0) (fun t => rowArray_regular hk (t,0)) j,
      fun h => (hx h).elim⟩
  choose V b hV hb ha using hw
  exact ⟨V,b,hV,hb,ha⟩

theorem RelayTable.progressive (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (j) :
    (b j).IsRegular ∧ #(Point δ) < b j := by
  have hb := terminal_tcf_possible hk hp (h.ultra j) (h.value j)
  obtain ⟨⟨t,_|n⟩,ht⟩ := hb.lower (rowArray_regular hk)
  · exact ⟨hb.1,((hp t).trans ((lt_omegaStep _).trans (Order.lt_succ _))).trans_le ht⟩
  exact ⟨hb.1,((hp t).trans (lt_finStep_succ _ n)).trans_le ht⟩

theorem RelayTable.join (h : RelayTable k μ G E Q V b)
    (hc : CutLaw (relaySites k μ G E Q) i U) :
    CutLaw Q i (U.fubini V) := by
  refine ⟨hc.ultra.fubini _ h.ultra,?_,?_⟩
  · exact U.eventually_mono hc.sites fun j hj =>
      (V j).eventually_mono (h.active j hj.1).cut.sites
        fun t ht => ⟨ht.1,(show t < j from ht.2).trans (show j < i from hj.2)⟩
  intro t ht
  exact U.eventually_mono (U.eventually_and hc.sites (hc.finalSeg t ht)) fun j hj =>
    (h.active j hj.1.1).cut.finalSeg t hj.2

end InfinitaryCombinatorics.PCF
