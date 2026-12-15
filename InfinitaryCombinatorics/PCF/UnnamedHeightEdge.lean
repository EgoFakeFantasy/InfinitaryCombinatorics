import InfinitaryCombinatorics.PCF.EdgeLimit

/-!
# A nonstandard boundary inside the square has an unnamed ω-limit

The heights are read by the given U. Both the actual strictly
increasing sequence of cofinalities and its true tail product are
retained; the intermediate limit cannot be a prescribed ω-block.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

/-- An ordered cofinal sequence of misses with a true tail product.
Its label limit sits at a block endpoint missing from the *entire*
prescribed list. -/
def UnnamedHeightEdge (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (χ τ : Cardinal.{u}) (m : ℕ) : Prop :=
  ∃ l < m, 0 < l ∧ ∃ ξ, ξ = omegaStep^[l+1] χ ∧ ξ.IsSingular ∧ ξ.ord.cof = ℵ₀ ∧
    χ < ξ ∧ ξ < τ ∧ (∀ t, omegaStep (k t) ≠ ξ) ∧
    GammaRepresentable ξ (Order.succ ξ.ord.cof) ℵ₀ τ ∧ τ ≤ pseudopower ξ ∧
    ∃ (f : Point (ℵ₀ : Cardinal.{u}) → Point δ → ℕ)
      (b : Point (ℵ₀ : Cardinal.{u}) → Cardinal.{u}),
      HeightCutChain U (MissingHeight (rowArray k) (fun j n => (j,n+1)) U τ) ℵ₀ f ∧
      (∃ x, ∀ y ≥ x, HeightDiverges U (f y)) ∧ StrictMono b ∧ Factors b ξ ∧
      (∀ x, χ < b x ∧ b x < τ ∧
        HasTrueCofinality (frame (pairedRow k (f x)) U) (length (b x))) ∧
      HasTrueCofinality (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ)

theorem CutLaw.unnamed_edge (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hτ : τ.IsRegular) (hn : τ ∉ range (horizontalRow k 0))
    {m : ℕ} (hm : τ ≤ omegaStep^[m] (k i))
    (hh : NonstandardHeightCut (rowArray k) (fun j n => (j,n+1)) U τ) :
    UnnamedHeightEdge k U (k i) τ m := by
  obtain ⟨θ,hθ,f,b,hf,hd,hb,hv,hT⟩ := hh
  have ht (x) : HasTrueCofinality (frame (pairedRow k (f x)) U) (length (b x)) :=
    (raw_height_iff hk hp h.ultra _ _).mp (hv x).2.2
  have hl (x) : k i < b x :=
    h.lower hc hg hi hs (fun j => finStep_regular (hk j) (f x j))
      (fun j => lt_finStep_succ _ (f x j)) (ht x)
  obtain ⟨l,hlm,ξ,he,hs',hx,hxt,ho,heθ,ha⟩ := height_labels_in_blocks hθ hτ (hk i)
    hb hl (fun x => (hv x).1) (fun x => (hv x).2.1) hm
  subst heθ
  have hfull := hT (by
    rintro ⟨j,_|n⟩
    · exact (hk j).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk j).trans_lt (lt_finStep_succ _ n))
  have hr := ha.edge_representation hs' ho hθ hτ hfull
  have hu := hr.le_pp.trans_eq (ppGammaStrict_cof hs')
  have hi' (t) (he' : omegaStep (k t) = ξ) : False := by
    rw [← he',hw] at hu
    exact hn ⟨t,le_antisymm (Order.succ_le_iff.mpr (he'.trans_lt hxt)) hu⟩
  refine ⟨l,hlm,?_,ξ,he,hs',ho,hx,hxt,hi',hr,hu,f,b,hf,hd,hb,ha,
    fun x => ⟨hl x,(hv x).1,ht x⟩,hfull⟩
  exact Nat.pos_of_ne_zero (fun ez => hi' i (by simpa [ez] using he.symm))

end InfinitaryCombinatorics.PCF
