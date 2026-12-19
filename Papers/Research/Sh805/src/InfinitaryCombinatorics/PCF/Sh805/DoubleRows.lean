import InfinitaryCombinatorics.PCF.Sh805.CommonCuts
import InfinitaryCombinatorics.PCF.Sh805.SplitLaws
import InfinitaryCombinatorics.PCF.Sh805.StationLadders

/-!
# The inner and outer rows on a common family of cuts

Test values are fixed on their actual signed ladders.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section SignedRowLadder

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem signed_row_ladder (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints X) (hc : Order.cof (Iio i) = ℵ₀)
    (P : ℕ × ℕ → Point δ → Prop) :
    ∃ e b, ∃ z : ℕ × ℕ → Prop, StationRowLadder k X i (fun _ _ => True) (fun n _ => n) e b ∧
      ∀ t, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l => (P t l ↔ z t) := by
  obtain ⟨V,hV⟩ := prefix_cut_exists hi
  let z t := V.Eventually (P t)
  have hsign (t) : V.Eventually fun l => (P t l ↔ z t) := by
    rcases hV.ultra.eventually_or_eventually_not (P t) with he|he
    · exact V.eventually_mono he fun _ hl => iff_of_true hl he
    have hn : ¬ z t := fun hz => hV.ultra.1.not_eventually_of_forall_not
      (fun _ hx => hx.1 hx.2) (V.eventually_and he hz)
    exact V.eventually_mono he fun _ hl => iff_of_false hl hn
  obtain ⟨e,b,w,hw⟩ := hV.prescribed_station h hc (M := fun _ _ => True)
    (fun _ => V.eventually_of_forall fun _ => trivial) (fun n _ => n)
    (fun t l => P t l ↔ z t) hsign
  exact ⟨e,b,z,w,hw⟩

theorem StationRowLadder.all_size
    (w : StationRowLadder k X i (fun _ _ => True) (fun n _ => n) e b)
    (h : CutRowData k μ G C) (n : ℕ) :
    (b n).IsRegular ∧ δ < b n := by
  obtain ⟨V,hV,hv⟩ := w.read (n := n) (m := n) (fun _ => rfl)
  have hr (l) : (horizontalRow k n l).IsRegular := rowArray_regular h.aleph (l,n)
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  exact ⟨true_length_regular hr hV.ultra.1 hv,(h.large i).trans
    (hV.lower h.continuous h.strict hl
      (h.continuous.singular h.strict hl h.uncountable (h.large i))
      hr (base_lt_horizontalRow k n) hv)⟩

end SignedRowLadder

section LeafLengthTable

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem leaf_length_table (h : CutRowData k μ G C)
    (ht : T ⊆ StrictLimitPoints X) (hn : T.Nonempty)
    (hc : ∀ i ∈ T, Order.cof (Iio i) = ℵ₀)
    (P : ℕ × ℕ → Point δ → Prop) :
    ∃ (x : Point δ → ℕ → Point δ) (L : ℕ → Point δ → Cardinal.{u})
      (s : ℕ × ℕ → Point δ → Prop),
      (∀ n j, (L n j).IsRegular ∧ δ < L n j) ∧
      ∀ j ∈ T, StationRowLadder k X j (fun _ _ => True)
        (fun n _ => n) (x j) (fun n => L n j) ∧
        ∀ t, (innerCutLaw x j).Eventually fun l => (P t l ↔ s t j) := by
  classical
  let _ : Nonempty (Point δ) := ⟨hn.choose⟩
  choose! y b v hv hz using fun j (hj : j ∈ T) => signed_row_ladder h (ht hj) (hc j hj) P
  let L (n : ℕ) j := if j ∈ T then b j n else horizontalRow k n j
  refine ⟨y,L,fun t j => v j t,?_,fun j hj => ?_⟩
  · intro n j
    by_cases hj : j ∈ T
    · rw [show L n j = b j n from by simp [L, hj]]
      exact (hv j hj).all_size h n
    rw [show L n j = horizontalRow k n j from by simp [L, hj]]
    exact ⟨rowArray_regular h.aleph (j,n),(h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  have he : (fun n => L n j) = b j := funext fun _ => by simp [L, hj]
  rw [he]
  exact ⟨hv j hj,hz j hj⟩

end LeafLengthTable

section DoubleRowSource

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

/-- The owners e and leaves x are actual ladders, not just addresses
of smaller factors in equivalent products. L, b and c are respectively
the inner, direct and iterated lengths. Test signs on the sum are
recorded before cutting any inner ladder back to a tail. -/
structure DoubleRowSource (k : Point δ → Cardinal.{u}) (T X : Set (Point δ))
    (i : Point δ) (P : ℕ × ℕ → Point δ → Prop)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (L : ℕ → Point δ → Cardinal.{u}) (b c : ℕ → Cardinal.{u}) (z : ℕ × ℕ → Prop) :
    Prop where
  increasing : StrictMono e
  outer : ∀ m, e m ∈ T ∩ Iio i
  cofinal : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  inner : ∀ j ∈ range e, StationRowLadder k X j (fun _ _ => True)
    (fun n _ => n) (x j) (fun n => L n j)
  size : ∀ n j, (L n j).IsRegular ∧ δ < L n j
  direct : ∀ n, HasTrueCofinality (frame (horizontalRow k n)
    ((Ideal.finiteSet ℕ).pushforward e)) (length (b n))
  over : ∀ n, HasTrueCofinality (frame (L n)
    ((Ideal.finiteSet ℕ).pushforward e)) (length (c n))
  addr : ∀ l, q l ∈ range e
  cells : ∀ j ∈ range e, (innerCutLaw x j).Eventually fun l => q l = j ∧ l ∉ range e
  sign : ∀ t, (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually
    fun l => (P t l ↔ z t)

theorem DoubleRowSource.split (w : DoubleRowSource k T X i P e x q L b c z)
    (hp : K.IsProper) (hl : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    SplitLaw K (innerCutLaw x) (range e) q :=
  ⟨hp,hl _ ((Ideal.finiteSet ℕ).eventually_of_forall fun m => mem_range_self m),
    fun _ _ => Ideal.finiteSet_isProper.pushforward _,
    fun j hj => (innerCutLaw x j).eventually_mono (w.cells _ hj) fun _ hl' => hl'.1⟩

end DoubleRowSource

section DoubleRowValues

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem DoubleRowSource.products (w : DoubleRowSource k T X i P e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) :
    FullReturnProducts k e e x c b := by
  have hp := Ideal.finiteSet_isProper.pushforward e
  have hs := w.split hp (fun _ h => h)
  refine ⟨w.increasing,fun m => mem_range_self m,fun _ h => h,hs.proper_flat,?_,w.direct⟩
  intro n
  have hr (j) := (w.size n j).1
  have hw (j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  obtain ⟨Φ,hΦ⟩ := hs.order hr hw (fun j hj => (w.inner j hj).actual n)
  exact (hΦ.tcf hp hs.proper_flat hr hw).mp (w.over n)

theorem DoubleRowSource.leaf_tail (w : DoubleRowSource k T X i P e x q L b c z)
    (hU : U.IsUltrafilterDual)
    (hle : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le U) :
    CutLaw X i U := by
  refine ⟨hU,hle _ ?_,fun j hj => hle _ ?_⟩
  · refine (Ideal.finiteSet ℕ).eventually_of_forall fun t => ?_
    have hp := w.inner (e t) (mem_range_self t)
    exact (Ideal.finiteSet ℕ).eventually_of_forall fun l =>
      ⟨(hp.sites l).1,lt_trans (show x (e t) l < e t from (hp.sites l).2) (show e t < i from (w.outer t).2)⟩
  have he : ((Ideal.finiteSet ℕ).pushforward e).Eventually (· ∈ range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun l => mem_range_self l
  let J := (Ideal.finiteSet ℕ).pushforward e
  exact J.eventually_mono (J.eventually_and he (w.cofinal _ hj))
    fun l hl => (w.inner l hl.1).finalSeg _ hl.2

end DoubleRowValues

section DoubleRowChoices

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
  have hs : J.Eventually (· ∈ T) := (Ideal.finiteSet ℕ).eventually_of_forall fun r => (ho r).1
  change J.Eventually fun j => (innerCutLaw x j).Eventually fun l => P t l ↔ z t
  apply J.eventually_mono (J.eventually_and hs (hle _ (hz t)))
  intro j hj
  exact (innerCutLaw x j).eventually_mono ((hx _ hj.1).2 t)
    fun _ hv => hv.trans hj.2

end DoubleRowChoices

section SharedCutSpine

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

structure SharedCutSpine (k : Point δ → Cardinal.{u}) (E H T X : Set (Point δ))
    (i : Point δ) (a : ℕ) (P : ℕ × ℕ → Point δ → Prop)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (L : ℕ → Point δ → Cardinal.{u}) (b c : ℕ → Cardinal.{u}) (z : ℕ × ℕ → Prop) :
    Prop extends DoubleRowSource k T X i P e x q L b c z where
  owners : T ⊆ H
  pool : X ⊆ E
  countable : X.Countable
  high : ∀ j ∈ insert i T, ∀ U, CutLaw X j U → ∃ τ, FullRowsOn k U j a τ

theorem SharedCutFamily.spine (w : SharedCutFamily k E H a)
    (h : CutRowData k μ G C) (hc : ∀ j ∈ H, Order.cof (Iio j) = ℵ₀)
    (hi : i ∈ H ∩ StrictLimitPoints H) (P : ℕ × ℕ → Point δ → Prop) :
    ∃ T X e x q L b c z, SharedCutSpine k E H T X i a P e x q L b c z := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hi.2
  have haux (j) (hj : j ∈ ({i} : Set (Point δ))) : Order.cof (Iio j) = ℵ₀ ∧
      ∃ K, CutLaw H j K ∧ ∀ _ : PUnit.{u+1}, K.Eventually fun _ => True := by
    rw [show j = i from hj]
    exact ⟨hc i hi.1,W,hW,fun _ => W.eventually_of_forall fun _ => trivial⟩
  obtain ⟨T,ht,htc,hlim,_⟩ := shared_cut_selection (singleton_nonempty i)
    (countable_singleton i) (fun (_ : PUnit.{u+1}) _ => True) haux
  have hi' := hlim (mem_singleton i)
  obtain ⟨X,hx,hxc,hacc,hhigh⟩ := w (insert i T) (insert_subset hi.1 ht)
    (insert_nonempty _ _) (htc.insert _)
  obtain ⟨e,x,q,L,b,c,z,p⟩ := double_row_choices h hi' (hc _ hi.1)
    (show T ⊆ StrictLimitPoints X from (subset_insert _ _).trans hacc)
    (fun j hj => hc _ (ht hj)) P
  exact ⟨T,X,e,x,q,L,b,c,z,p,ht,hx,hxc,hhigh⟩

end SharedCutSpine

end InfinitaryCombinatorics.PCF
