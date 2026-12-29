import Formalizations.PullbackSpectrumMAD.IndexCompression

/-! The finite-prefix tables and their deterministic shift bookkeeping. -/
noncomputable section
open Set Cardinal
open scoped Cardinal

namespace PullbackSpectrumMAD

/-- The exact block table extracted from S(μ), before integer column tagging. -/
structure BlockTable (I L : Type) where
  entry : I → ℕ → L
  upper : ∀ D : Set L, ℵ₀ ≤ #D →
    #{i : I | InfHits entry i D} ≤ spectrumF (#D)
  row_injective : ∀ i, Function.Injective (entry i)
  eventually_ne : ∀ i j, i ≠ j → ∃ N : ℕ,
    ∀ n, N ≤ n → entry i n ≠ entry j n

theorem indexS_block_table {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) (hcf : μ.ord.cof = ℵ₀)
    (hS : IndexS μ) :
    Nonempty (BlockTable (Quotient.out ((Order.succ μ) : Cardinal.{0})) (Quotient.out μ)) := by
  classical
  let I := Quotient.out ((Order.succ μ) : Cardinal.{0})
  let L := Quotient.out μ
  have hI : #I = Order.succ μ := Cardinal.mk_out _
  have hL : #L = μ := Cardinal.mk_out _
  obtain ⟨z, hz⟩ := hS
  let J := Set.range z
  have hIR : #J = #I := sparse_range_card (by rw [hL, hI]) (hL.symm ▸ hμ) hz
  obtain ⟨ei⟩ := Cardinal.eq.mp hIR.symm
  obtain ⟨e, he⟩ := enumerate_sparse (sparse_on_range hz)
  have heS : SparseSupport (fun i => Set.range (e i)) := by
    convert sparse_on_range hz using 1
    funext i
    exact he i
  obtain ⟨el⟩ := Cardinal.eq.mp (prefix_alphabet_card (L := L) (hL.symm ▸ hμ.le))
  let t : I → ℕ → L := fun i n => el (prefixCode (e (ei i)) n)
  refine ⟨⟨t, ?_, ?_, ?_⟩⟩
  · intro D hD
    let V : Set (List L) := el ⁻¹' D
    have hV : #V = #D := Cardinal.mk_preimage_equiv el D
    have hbound := prefix_block_upper heS
      (by rw [hIR, hI, hL]) (hL.symm ▸ hcf) (hL.symm ▸ hμ) V (hV.symm ▸ hD)
    have heq : #{i : I | InfHits t i D} =
        #{j : J | InfHits (fun i n => prefixCode (e i) n) j V} :=
      Cardinal.mk_subtype_of_equiv (fun j : J => InfHits (fun i n => prefixCode (e i) n) j V) ei
    rw [heq]
    simpa [hV] using hbound
  · intro i n m h
    have hp : prefixCode (e (ei i)) n = prefixCode (e (ei i)) m := el.injective h
    have hlen := congrArg List.length hp
    simpa only [prefixCode, List.length_ofFn, Nat.add_right_cancel_iff] using hlen
  · intro i j hij
    have hr : Set.range (e (ei i)) ≠ Set.range (e (ei j)) := by
      intro hh
      rw [he, he] at hh
      exact hij (ei.injective (Subtype.ext hh))
    obtain ⟨N, hN⟩ := prefix_eventually_ne hr
    exact ⟨N, fun n hn heq => hN n hn (el.injective heq)⟩

theorem spectrumF_continuum : spectrumF (𝔠 : Cardinal.{0}) = 𝔠 := by
  have hc : ℵ₀ < (𝔠 : Cardinal.{0}).ord.cof := by
    exact Cardinal.lt_cof_ord_power (a := ℵ₀) (b := 2) le_rfl Cardinal.one_lt_two
  simp [spectrumF, ne_of_gt hc]

/-- ADS disjoint tails bound infinite hits, not merely whole-support containment. -/
theorem tailADS_infHit_bound {I L : Type} {e : I → ℕ → L}
    (h : TailADS e) (D : Set L) (hD : #D < #L) :
    #{i : I | InfHits e i D} ≤ #D := by
  classical
  let C : Set I := {i | InfHits e i D}
  change #C ≤ #D
  by_contra hn
  have hlt : #D < #C := lt_of_not_ge hn
  let K := Quotient.out ((Order.succ (#D)) : Cardinal.{0})
  have hK : #K = Order.succ (#D) := Cardinal.mk_out _
  obtain ⟨emb⟩ := (Cardinal.le_def K C).mp (hK.trans_le (Order.succ_le_of_lt hlt))
  let j : K → I := fun k => (emb k).val
  have hj : Function.Injective j := fun a b hab => emb.injective (Subtype.ext hab)
  let X : Set I := Set.range j
  have hX : #X = #K := Cardinal.mk_range_eq j hj
  obtain ⟨N, hN⟩ := h.2 X (hX.trans_le (hK.trans_le (Order.succ_le_of_lt hD)))
  have hchoose : ∀ x : X, ∃ n, N x ≤ n ∧ e x n ∈ D := by
    intro x
    obtain ⟨k,hk⟩ := x.property
    exact hk ▸ (emb k).property (N x)
  choose n hn hmem using hchoose
  let q : X → D := fun x => ⟨e x (n x), hmem x⟩
  have hq : Function.Injective q := by
    intro a b hab
    by_contra hne
    exact hN a b hne (n a) (n b) (hn a) (hn b) (congrArg (fun x : D => x.val) hab)
  have hc := Cardinal.mk_le_of_injective hq
  rw [hX, hK] at hc
  exact (not_le_of_gt (Order.lt_succ (#D))) hc

def blockTable_of_ADS {I L : Type} {e : I → ℕ → L}
    (h : TailADS e) (hL : ℵ₀ < #L) (hcf : (#L).ord.cof = ℵ₀)
    (hI : #I = Order.succ (#L)) : BlockTable I L := by
  refine ⟨e,?_,h.1,?_⟩
  · intro D hD
    rcases lt_trichotomy (#D) (#L) with hlt | heq | hgt
    · exact (tailADS_infHit_bound h D hlt).trans (le_spectrumF _)
    · calc
        _ ≤ #I := Cardinal.mk_set_le _
        _ = spectrumF (#D) := by rw [heq,hI]; simp [spectrumF,hL,hcf]
    · exact (Cardinal.mk_set_le _).trans (hI.trans_le
        ((Order.succ_le_of_lt hgt).trans (le_spectrumF _)))
  · intro i j hij
    let X : Set I := {i,j}
    have hX : #X ≤ #L := by
      let : Countable X := ((Set.finite_singleton j).insert i).countable.to_subtype
      exact Cardinal.mk_le_aleph0.trans hL.le
    obtain ⟨N,hN⟩ := h.2 X hX
    let iX : X := ⟨i,by simp [X]⟩
    let jX : X := ⟨j,by simp [X]⟩
    refine ⟨max (N iX) (N jX), fun n hn => ?_⟩
    exact hN iX jX (fun he => hij (congrArg (fun x : X => x.val) he))
      n n ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)

/-- Pointwise separated tails (the manuscript's condition (4)). -/
def PointSeparated {I L : Type} (e : I → ℕ → L) : Prop :=
  ∀ X : Set I, #X ≤ #L → ∃ N : X → ℕ,
    ∀ i j : X, i ≠ j → ∀ n, N i ≤ n → N j ≤ n → e i n ≠ e j n

/-- Tagging the coordinate turns pointwise separated tails into the genuine
pairwise disjoint tail supports of ADS. -/
theorem tailADS_of_pointSeparated {I L : Type} {e : I → ℕ → L}
    (hL : ℵ₀ ≤ #L) (h : PointSeparated e) :
    TailADS (fun i n => (n, e i n)) := by
  constructor
  · intro i a b hab
    exact congrArg Prod.fst hab
  · intro X hX
    have hprod : #(ℕ × L) = #L := by
      rw [Cardinal.mk_prod, Cardinal.mk_nat]
      simp [Cardinal.aleph0_mul_eq hL]
    obtain ⟨N,hN⟩ := h X (hprod ▸ hX)
    refine ⟨N,fun i j hne n m hn hm he => ?_⟩
    have heq : n = m := congrArg Prod.fst he
    subst m
    exact hN i j hne n hn hm (congrArg Prod.snd he)

/-- Exact indexed ADS data at a cardinal, with disjoint finite tails. -/
def IndexADS (μ : Cardinal.{0}) : Prop :=
  ∃ e : Quotient.out ((Order.succ μ) : Cardinal.{0}) → ℕ → Quotient.out μ, TailADS e

theorem indexS_of_indexADS {μ : Cardinal.{0}} (h : IndexADS μ) : IndexS μ := by
  obtain ⟨e,he⟩ := h
  exact indexS_of_ADS e he

/-- Transport the ADS data across arbitrary carriers of the indicated sizes. -/
theorem indexADS_of_types {I L : Type} {μ : Cardinal.{0}}
    {e : I → ℕ → L} (hI : #I = Order.succ μ) (hL : #L = μ)
    (h : TailADS e) : IndexADS μ := by
  classical
  let I0 := Quotient.out ((Order.succ μ) : Cardinal.{0})
  let L0 := Quotient.out μ
  obtain ⟨ei⟩ := Cardinal.eq.mp ((Cardinal.mk_out _).trans hI.symm : #I0 = #I)
  obtain ⟨el⟩ := Cardinal.eq.mp (hL.trans (Cardinal.mk_out _).symm : #L = #L0)
  let t : I0 → ℕ → L0 := fun i n => el (e (ei i) n)
  refine ⟨t,?_,?_⟩
  · intro i a b he
    exact h.1 (ei i) (el.injective he)
  · intro X hX
    let Y : Set I := ei '' X
    have hY : #Y = #X := Cardinal.mk_image_eq ei.injective
    have hYL : #Y ≤ #L := hY.trans_le (hX.trans_eq ((Cardinal.mk_out _).trans hL.symm))
    obtain ⟨N,hN⟩ := h.2 Y hYL
    let q : X → Y := fun x => ⟨ei x,⟨x,x.property,rfl⟩⟩
    refine ⟨fun x => N (q x),?_⟩
    intro i j hij n m hn hm he
    have hne : q i ≠ q j := fun heq =>
      hij (Subtype.ext (ei.injective (congrArg (fun x : Y => x.val) heq)))
    exact hN (q i) (q j) hne n m hn hm (el.injective he)

theorem indexADS_of_pointSeparated {I L : Type} {μ : Cardinal.{0}}
    {e : I → ℕ → L} (hμ : ℵ₀ ≤ μ) (hI : #I = Order.succ μ) (hL : #L = μ)
    (h : PointSeparated e) : IndexADS μ := by
  have hprod : #(ℕ × L) = μ := by
    rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_id,Cardinal.lift_id,hL]
    exact Cardinal.aleph0_mul_eq hμ
  exact indexADS_of_types hI hprod (tailADS_of_pointSeparated (hL.symm ▸ hμ) h)

/-- The exact forward index extraction of Theorem C from a P(D) witness and
separation of every at-most-μ subfamily. -/
theorem indexADS_of_separated_P {A : Type} (π : A → ℕ → A)
    {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (X D : Set A) (hX : #X = Order.succ μ) (hD : #D = μ)
    (hP : ∀ a ∈ X, ∀ n, π a n ∈ D)
    (hsep : ∀ Y : Set A, Y ⊆ X → #Y ≤ μ → ∃ N : Y → ℕ,
      ∀ a b : Y, a ≠ b → ∀ n, N a ≤ n → N b ≤ n → π a n ≠ π b n) :
    IndexADS μ := by
  let e : X → ℕ → D := fun a n => ⟨π a n, hP a a.property n⟩
  have h : PointSeparated e := by
    intro Z hZ
    let Y : Set A := Subtype.val '' Z
    have hYX : Y ⊆ X := by
      rintro a ⟨b,hb,rfl⟩
      exact b.property
    have hY : #Y ≤ μ :=
      (Cardinal.mk_image_eq Subtype.val_injective).trans_le (hZ.trans_eq hD)
    obtain ⟨N,hN⟩ := hsep Y hYX hY
    let q : Z → Y := fun z => ⟨z.val.val,⟨z.val,z.property,rfl⟩⟩
    refine ⟨fun z => N (q z),?_⟩
    intro a b hab n ha hb heq
    have hne : q a ≠ q b := fun he =>
      hab (Subtype.ext (Subtype.ext (congrArg (fun x : Y => x.val) he)))
    exact hN (q a) (q b) hne n ha hb (congrArg (fun x : D => x.val) heq)
  exact indexADS_of_pointSeparated hμ hX hD h

end PullbackSpectrumMAD
