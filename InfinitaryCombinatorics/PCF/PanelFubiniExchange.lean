import InfinitaryCombinatorics.PCF.TerminalTransposeLaw

/-!
# Anchored exchange before any height-law choices on one reflected club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}


  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
/-- No width condition for the three-law exchange. The last assertion
upgrades that conclusion to agreement at inner laws for narrow rows. -/
theorem ReceiverData.fubini_exchange (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧ ∀ i U τ, CutLaw T i U →
      TerminalDefect k μ U τ → ∃ V b s, ExactPanel k μ B R i U τ V b ∧ PureProfile k V s ∧
        (∀ J : Point δ → Ideal (ULift.{u} ℕ), (∀ j, FreeHeights (J j)) → ∃ c, JointOrders k U τ V b s J c) ∧
        ∀ L, FreeHeights L → NarrowAlong k R i τ L →
          U.Eventually fun j => SameInnerOrder k τ (V j) L (s j) := by
  obtain ⟨Y,hy,hY,hf,hp⟩ := h.exact_panels hd hu hk hc hg he hw hdm hRE hED hR
  refine ⟨Y,hy,hY,hf,?_⟩
  intro i U τ hU ht
  obtain ⟨V,b,hv,_⟩ := hp i U τ hU ht
  have hk' (j) := (hu.trans (hk j)).le
  have hp' (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨s,hs⟩ := hv.pure hk'
  exact ⟨V,b,s,hv,hs,
    fun _ hJ => hv.exchange hs hk' hp' hw h.system hU.ultra ht hJ,
    fun _ hL hn => hv.common_law hs hk' hp' hw h.system hU.ultra ht hL hn⟩

end InfinitaryCombinatorics.PCF
