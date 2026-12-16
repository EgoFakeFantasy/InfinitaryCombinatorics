import InfinitaryCombinatorics.PCF.CutPanelCap

/-!
# One height threshold defeats every bounded-window covering on a stationary reservoir
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
def PanelCover (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (a : ℕ) : Prop :=
  ∃ b, ∃ l < i, ∃ B, LowArrayCap k i B ∧
    ∀ j ∈ E, l < j → j < i → ∃ n ≥ a, n ≤ b ∧ (j,n+1) ∈ B

theorem FullRowsOn.no_panel (v : FullRowsOn k U i a τ)
    (h : CutRowData k μ G C) (w : CutLaw E i U) (ha : 0 < a) :
    ¬ PanelCover k E i a := by
  rintro ⟨b,l,hl,B,hB,hcov⟩
  have hz : ∀ n ≥ a, U.Eventually (fun j => (j,n+1) ∉ B) :=
    fun n hn => hB.reject h w v hn (ha.trans_le hn)
  have hp := w.panel (H := fun _ n j => (j,n+1) ∉ B) hz b
  apply w.ultra.1.not_eventually_of_forall_not _ (U.eventually_and hp (w.finalSeg _ hl))
  intro j hj
  obtain ⟨n,hn,hn',hh⟩ := hcov j hj.1.1 hj.2 hj.1.2.1
  exact hj.1.2.2 n hn hn' hh

theorem FiniteRowClub.omega_of_panel_cover (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hS : PcfProject.Stationary S) (hD : IsClub D)
    (hcov : ∀ i ∈ D, Order.cof (Iio i) = ℵ₀ → i ∈ StrictLimitPoints S →
      ∀ a, 0 < a → PanelCover k S i a) :
    OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨C,E,G,d,a,hE,h,_,_,ha,w,_⟩ := hf.panel_reservoir hm hd hu hk hb hg hc he hw hn hS
  obtain ⟨i,⟨U,⟨u,hi,τ,v⟩,_⟩,hD'⟩ := w.many D hD _ hD
  exact v.no_panel h (u.enlarge hE) ha
    (hcov i hD' hi (u.enlarge hE).strict_limit a ha)

end InfinitaryCombinatorics.PCF
