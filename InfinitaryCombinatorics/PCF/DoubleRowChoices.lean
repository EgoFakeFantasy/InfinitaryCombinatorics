import InfinitaryCombinatorics.PCF.DoubleRowValues

/-!
# Selecting the ordered owners after the inner sign tables
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem double_row_choices (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints T) (hci : Order.cof (Iio i) = ℵ₀)
    (ht : T ⊆ StrictLimitPoints X)
    (hc : ∀ j ∈ T, Order.cof (Iio j) = ℵ₀)
    (P : ℕ × ℕ → Point δ → Prop) :
    ∃ e x q L b c z, DoubleRowSource k T X i P e x q L b c z := by
  obtain ⟨l,hl⟩ := hi.1
  obtain ⟨j,hj,_⟩ := hi.2 _ hl
  obtain ⟨x,L,s,hL,hx⟩ := leaf_length_table h ht ⟨j,hj⟩ hc P
  obtain ⟨f,_,z,w,hz⟩ := signed_row_ladder h hi hci s
  let A : ℕ ⊕ ℕ → Point δ → Cardinal.{u} := Sum.elim L (horizontalRow k)
  have hp (n : ℕ ⊕ ℕ) (j : Point δ) : (A n j).IsRegular ∧ #(Point δ) < A n j := by
    rw [Point,mk_ord_toType]
    cases n with
    | inl n => exact hL n j
    | inr n =>
      exact ⟨rowArray_regular h.aleph (j,n),(h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  obtain ⟨e,u,he,hf,hle,hu⟩ := thin_return_ladder w.increasing
    (A := A) (fun n j => (hp n j).1) (fun n j => (hp n j).2)
  have ho (m) : e m ∈ T ∩ Iio i := by
    obtain ⟨r,hr⟩ := hf m
    exact hr ▸ w.sites r
  have hx' (m) := (hx _ (ho m).1).1
  obtain ⟨q,hq,hcell⟩ := low_cut_owner (x := x) he
    (fun m => (Ideal.finiteSet ℕ).eventually_of_forall fun n => ((hx' m).sites n).2)
    (fun m => (hx' m).finalSeg)
  refine ⟨e,x,q,L,u ∘ Sum.inr,u ∘ Sum.inl,z,he,ho,fun l hl => hle _ (w.finalSeg _ hl),
    ?_,hL,fun n => hu (.inr n),fun n => hu (.inl n),hq,?_,?_⟩
  · rintro _ ⟨r,rfl⟩
    exact hx' r
  · rintro _ ⟨r,rfl⟩
    exact hcell r
  intro t
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hs : J.Eventually T := (Ideal.finiteSet ℕ).eventually_of_forall fun r => (ho r).1
  change J.Eventually fun j => (innerCutLaw x j).Eventually fun l => P t l ↔ z t
  apply J.eventually_mono (J.eventually_and hs (hle _ (hz t)))
  intro j hj
  exact (innerCutLaw x j).eventually_mono ((hx _ hj.1).2 t)
    fun _ hv => hv.trans hj.2

end InfinitaryCombinatorics.PCF
