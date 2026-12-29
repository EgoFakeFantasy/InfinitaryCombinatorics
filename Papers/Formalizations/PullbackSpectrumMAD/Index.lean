import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable

/-! Cardinal index and finite-prefix reconstruction for the pullback spectrum. -/
noncomputable section
open Set Cardinal
open scoped Cardinal

namespace PullbackSpectrumMAD
universe u

/-- The exact profile F from the manuscript (only infinite inputs are used). -/
def spectrumF (θ : Cardinal.{u}) : Cardinal.{u} :=
  if ℵ₀ < θ ∧ θ.ord.cof = ℵ₀ then Order.succ θ else θ

theorem le_spectrumF (θ : Cardinal.{u}) : θ ≤ spectrumF θ := by
  unfold spectrumF
  split
  · exact Order.le_succ _
  · rfl

theorem spectrumF_le_succ (θ : Cardinal.{u}) : spectrumF θ ≤ Order.succ θ := by
  unfold spectrumF
  split
  · rfl
  · exact Order.le_succ _

theorem spectrumF_aleph0 : spectrumF (ℵ₀ : Cardinal.{u}) = ℵ₀ := by
  simp [spectrumF]

theorem spectrumF_mono : Monotone (spectrumF : Cardinal.{u} → Cardinal.{u}) := by
  intro a b hab
  rcases lt_or_eq_of_le hab with hlt | heq
  · exact (spectrumF_le_succ a).trans ((Order.succ_le_of_lt hlt).trans (le_spectrumF b))
  · rw [heq]

/-- Index rows with genuinely countably infinite supports and all local profile bounds. -/
def SparseSupport {I L : Type u} (z : I → Set L) : Prop :=
  (∀ i, #(z i) = ℵ₀) ∧
  ∀ D : Set L, ℵ₀ ≤ #D → #D < #L → #{i : I | z i ⊆ D} ≤ spectrumF (#D)

/-- The precise cardinal-wide index assertion S(μ). -/
def IndexS (μ : Cardinal.{u}) : Prop :=
  ∃ z : Quotient.out ((Order.succ μ) : Cardinal.{u}) → Set (Quotient.out μ), SparseSupport z

/-- The indexed countable concentration principle (sparse supports). -/
def OrdinarySparse {I L : Type u} (z : I → Set L) : Prop :=
  ∀ D : Set L, #D ≤ ℵ₀ → #{i : I | z i ⊆ D} ≤ ℵ₀

/-- Infinite unions with uniform cardinal bounds; used for decoded prefixes and support return. -/
theorem mk_iUnion_le_of_bound {I L : Type u} {f : I → Set L} {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hI : #I ≤ θ) (hf : ∀ i, #(f i) ≤ θ) :
    #(⋃ i, f i) ≤ θ := by
  calc
    #(⋃ i, f i) ≤ Cardinal.sum (fun i => #(f i)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : I => θ) := Cardinal.sum_le_sum _ _ hf
    _ = #I * θ := by rw [Cardinal.sum_const]; simp
    _ ≤ max (max #I θ) ℵ₀ := Cardinal.mul_le_max _ _
    _ = θ := by rw [max_eq_right hI, max_eq_left hθ]

/-- Exact disjoint-tail form of ADS needed by the index proof. -/
def TailADS {I L : Type u} (e : I → ℕ → L) : Prop :=
  (∀ i, Function.Injective (e i)) ∧
  ∀ X : Set I, #X ≤ #L → ∃ N : X → ℕ,
    ∀ i j : X, i ≠ j → ∀ n m, N i ≤ n → N j ≤ m → e i n ≠ e j m

theorem tailADS_support_bound {I L : Type u} {e : I → ℕ → L}
    (h : TailADS e) (D : Set L) (hD : #D < #L) :
    #{i : I | Set.range (e i) ⊆ D} ≤ #D := by
  classical
  let C : Set I := {i | Set.range (e i) ⊆ D}
  change #C ≤ #D
  by_contra hn
  have hlt : #D < #C := lt_of_not_ge hn
  let K := Quotient.out ((Order.succ (#D)) : Cardinal.{u})
  have hK : #K = Order.succ (#D) := Cardinal.mk_out _
  have he : #K ≤ #C := hK.trans_le (Order.succ_le_of_lt hlt)
  obtain ⟨emb⟩ := (Cardinal.le_def K C).mp he
  let j : K → I := fun k => (emb k).val
  have hj : Function.Injective j := fun a b hab => emb.injective (Subtype.ext hab)
  let X : Set I := Set.range j
  have hX : #X = #K := Cardinal.mk_range_eq j hj
  obtain ⟨N, hN⟩ := h.2 X (hX.trans_le (hK.trans_le (Order.succ_le_of_lt hD)))
  let q : X → D := fun x => ⟨e x (N x), by
    obtain ⟨k, hk⟩ := x.property
    have hsub := (emb k).property
    exact hsub ⟨N x, congrArg (fun i => e i (N x)) hk⟩⟩
  have hq : Function.Injective q := by
    intro a b hab
    by_contra hne
    exact hN a b hne (N a) (N b) le_rfl le_rfl (congrArg Subtype.val hab)
  have hc := Cardinal.mk_le_of_injective hq
  rw [hX, hK] at hc
  exact (not_le_of_gt (Order.lt_succ (#D))) hc

theorem tailADS_sparseSupport {I L : Type u} {e : I → ℕ → L}
    (h : TailADS e) : SparseSupport (fun i => Set.range (e i)) := by
  constructor
  · intro i
    let q : ULift.{u} ℕ → L := fun n => e i n.down
    have hq : Function.Injective q := fun a b hab => ULift.ext (h.1 i hab)
    have heq : Set.range q = Set.range (e i) := by
      ext x
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n.down, hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨ULift.up n, hn⟩
    change #(Set.range (e i)) = ℵ₀
    rw [← heq, Cardinal.mk_range_eq q hq]
    simp
  · intro D _ hD
    exact (tailADS_support_bound h D hD).trans (le_spectrumF _)

theorem indexS_of_ADS {μ : Cardinal.{u}}
    (e : Quotient.out ((Order.succ μ) : Cardinal.{u}) → ℕ → Quotient.out μ) (h : TailADS e) :
    IndexS μ := ⟨fun i => Set.range (e i), tailADS_sparseSupport h⟩

/-- The finite prefix of length n+1, used itself as a label. -/
def prefixCode {L : Type u} (e : ℕ → L) (n : ℕ) : List L :=
  List.ofFn (fun j : Fin (n+1) => e j.val)

/-- The label pools hit infinitely often, expressed without an arbitrary choice of ultrafilter. -/
def InfHits {I L : Type u} (t : I → ℕ → L) (i : I) (D : Set L) : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ t i n ∈ D

/-- The set of symbols decoded from a pool of finite-prefix labels. -/
def decodePool {L : Type u} (D : Set (List L)) : Set L :=
  ⋃ p : D, {x : L | x ∈ p.val}

theorem decodePool_card {L : Type u} {D : Set (List L)} {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hD : #D ≤ θ) : #(decodePool D) ≤ θ := by
  unfold decodePool
  apply mk_iUnion_le_of_bound hθ hD
  intro p
  let : Countable {x : L | x ∈ p.val} := p.val.finite_toSet.countable.to_subtype
  exact Cardinal.mk_le_aleph0.trans hθ

theorem range_subset_decodePool {I L : Type u} {e : I → ℕ → L} {i : I}
    {D : Set (List L)} (h : InfHits (fun i n => prefixCode (e i) n) i D) :
    Set.range (e i) ⊆ decodePool D := by
  rintro x ⟨k, rfl⟩
  obtain ⟨n, hkn, hnD⟩ := h k
  apply Set.mem_iUnion.mpr
  refine ⟨⟨prefixCode (e i) n, hnD⟩, ?_⟩
  change e i k ∈ List.ofFn (fun j : Fin (n+1) => e i j.val)
  exact List.mem_ofFn.mpr ⟨⟨k, Nat.lt_succ_of_le hkn⟩, rfl⟩

theorem prefix_hit_bound {I L : Type u} {e : I → ℕ → L}
    (hs : SparseSupport (fun i => Set.range (e i))) (D : Set (List L))
    (hθ : ℵ₀ ≤ #D) (hsmall : #D < #L) :
    #{i : I | InfHits (fun i n => prefixCode (e i) n) i D} ≤ spectrumF (#D) := by
  classical
  let E := decodePool D
  by_cases hempty : {i : I | InfHits (fun i n => prefixCode (e i) n) i D} = ∅
  · rw [hempty]; simp
  have hex : ∃ i : I, InfHits (fun i n => prefixCode (e i) n) i D := by
    by_contra hno
    apply hempty
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hi => hno ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hE : #E ≤ #D := decodePool_card hθ le_rfl
  have hEinf : ℵ₀ ≤ #E := by
    rw [← hs.1 i]
    exact Cardinal.mk_le_mk_of_subset (range_subset_decodePool hi)
  have hbound := hs.2 E hEinf (hE.trans_lt hsmall)
  exact (Cardinal.mk_le_mk_of_subset (fun i hi => range_subset_decodePool hi)).trans
    (hbound.trans (spectrumF_mono hE))

/-- Cardinal transport from an arbitrary witness type to the exact S(μ) carriers. -/
theorem indexS_of_types {I L : Type u} {μ : Cardinal.{u}} {z : I → Set L}
    (hI : #I = Order.succ μ) (hL : #L = μ) (hs : SparseSupport z) : IndexS μ := by
  classical
  let I0 := Quotient.out ((Order.succ μ) : Cardinal.{u})
  let L0 := Quotient.out μ
  have hi : #I0 = #I := (Cardinal.mk_out _).trans hI.symm
  have hl : #L0 = #L := (Cardinal.mk_out _).trans hL.symm
  obtain ⟨ei⟩ := Cardinal.eq.mp hi
  obtain ⟨el⟩ := Cardinal.eq.mp hl
  let z0 : I0 → Set L0 := fun i => el ⁻¹' z (ei i)
  have hs0 : SparseSupport z0 := by
    constructor
    · intro i
      let eq : z0 i ≃ z (ei i) :=
        { toFun := fun x => ⟨el x, x.property⟩
          invFun := fun x => ⟨el.symm x, by simpa [z0] using x.property⟩
          left_inv := fun x => Subtype.ext (el.symm_apply_apply x)
          right_inv := fun x => Subtype.ext (el.apply_symm_apply x) }
      exact (Cardinal.mk_congr eq).trans (hs.1 _)
    · intro D hinf hlt
      let D1 : Set L := el '' D
      let eq : D ≃ D1 :=
        { toFun := fun x => ⟨el x, ⟨x, x.property, rfl⟩⟩
          invFun := fun x => ⟨el.symm x, by
            obtain ⟨y, hy, hxy⟩ := x.property
            simpa [← hxy] using hy⟩
          left_inv := fun x => Subtype.ext (el.symm_apply_apply x)
          right_inv := fun x => Subtype.ext (el.apply_symm_apply x) }
      have hd : #D = #D1 := Cardinal.mk_congr eq
      have hh := hs.2 D1 (hd ▸ hinf) (hd ▸ hl ▸ hlt)
      let q : {i : I0 | z0 i ⊆ D} → {j : I | z j ⊆ D1} := fun i => ⟨ei i, by
        intro x hx
        have hx' : el.symm x ∈ z0 i := by simpa [z0] using hx
        exact ⟨el.symm x, i.property hx', el.apply_symm_apply x⟩⟩
      have hq : Function.Injective q := fun a b hh => Subtype.ext (ei.injective (congrArg Subtype.val hh))
      exact (Cardinal.mk_le_of_injective hq).trans (by simpa [hd] using hh)
  exact ⟨z0, hs0⟩

/-- Removing repeated rows retains the successor number of indices. -/
theorem sparse_range_card {I L : Type u} {z : I → Set L}
    (hI : #I = Order.succ (#L)) (hL : ℵ₀ < #L) (hs : SparseSupport z) :
    #(Set.range z) = #I := by
  apply le_antisymm Cardinal.mk_range_le
  by_contra hn
  have hlt : #(Set.range z) < #I := lt_of_not_ge hn
  have hR : #(Set.range z) ≤ #L := Order.lt_succ_iff.mp (hI ▸ hlt)
  let f : Set.range z → Set I := fun w => {i | z i = w.val}
  have hf : ∀ w, #(f w) ≤ #L := by
    intro w
    obtain ⟨i, hi⟩ := w.property
    have hh := hs.2 (z i) (by rw [hs.1]) (by rw [hs.1]; exact hL)
    rw [hs.1, spectrumF_aleph0] at hh
    exact (Cardinal.mk_le_mk_of_subset (fun j hj => by
      change z j = w.val at hj
      change z j ⊆ z i
      rw [hj, ← hi])).trans (hh.trans hL.le)
  have hU := mk_iUnion_le_of_bound hL.le hR hf
  have heq : (⋃ w, f w) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨z i, ⟨i, rfl⟩⟩, rfl⟩
  rw [heq, Cardinal.mk_univ, hI] at hU
  exact (not_le_of_gt (Order.lt_succ (#L))) hU

theorem sparse_on_range {I L : Type u} {z : I → Set L} (hs : SparseSupport z) :
    SparseSupport (fun w : Set.range z => w.val) := by
  classical
  choose rep hrep using (fun w : Set.range z => w.property)
  constructor
  · intro w
    change #w.val = ℵ₀
    rw [← hrep w]
    exact hs.1 _
  · intro D hD hlt
    let q : {w : Set.range z | w.val ⊆ D} → {i : I | z i ⊆ D} :=
      fun w => ⟨rep w, by
        change z (rep w) ⊆ D
        rw [hrep]; exact w.property⟩
    have hq : Function.Injective q := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      have h := congrArg (fun x => z x.val) hab
      simpa [q, hrep] using h
    exact (Cardinal.mk_le_of_injective hq).trans (hs.2 D hD hlt)

/-- Choose an ordinary enumerating sequence for each countably infinite support. -/
theorem enumerate_sparse {I L : Type u} {z : I → Set L} (hs : SparseSupport z) :
    ∃ e : I → ℕ → L, ∀ i, Set.range (e i) = z i := by
  classical
  have h : ∀ i : I, ∃ e : ℕ → L, Set.range e = z i := by
    intro i
    let : Infinite (z i) := Cardinal.aleph0_le_mk_iff.mp (by rw [hs.1])
    let : Countable (z i) := Cardinal.mk_le_aleph0_iff.mp (by rw [hs.1])
    obtain ⟨f, hf⟩ := Set.Countable.exists_surjective
      (s := z i) (Set.ne_empty_iff_nonempty.mp (by
        intro h0
        have hh := hs.1 i
        rw [h0] at hh
        exact Cardinal.aleph0_ne_zero.{u} (by simpa using hh.symm))) (Set.countable_coe_iff.mp inferInstance)
    let g : ℕ → L := fun n => (f n).val
    refine ⟨g, ?_⟩
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact (f n).property
    · intro hx
      obtain ⟨n, hn⟩ := hf ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩
  choose e he using h
  exact ⟨e, he⟩

/-- Distinct supports imply eventual distinction of their finite-prefix codes. -/
theorem prefix_eventually_ne {L : Type u} {e f : ℕ → L} (h : Set.range e ≠ Set.range f) :
    ∃ N : ℕ, ∀ n, N ≤ n → prefixCode e n ≠ prefixCode f n := by
  have hdiff : ∃ k, e k ≠ f k := by
    by_contra hn
    have : e = f := funext (fun k => Classical.not_not.mp (fun hk => hn ⟨k, hk⟩))
    exact h (congrArg Set.range this)
  obtain ⟨k, hk⟩ := hdiff
  refine ⟨k, fun n hkn heq => hk ?_⟩
  have hget : (prefixCode e n)[k]? = (prefixCode f n)[k]? :=
    congrArg (fun l : List L => l[k]?) heq
  have hlt : k < n+1 := Nat.lt_succ_of_le hkn
  have he : (prefixCode e n)[k]? = some (e k) := by
    unfold prefixCode
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt), List.getElem_ofFn]
  have hf : (prefixCode f n)[k]? = some (f k) := by
    unfold prefixCode
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt), List.getElem_ofFn]
  rw [he, hf] at hget
  exact Option.some.inj hget

/-- All finite-prefix labels live in a carrier of precisely the original infinite size. -/
theorem prefix_alphabet_card {L : Type u} (hL : ℵ₀ ≤ #L) :
    #(List L) = #L := by
  let : Infinite L := Cardinal.aleph0_le_mk_iff.mp hL
  exact Cardinal.mk_list_eq_mk L

/-- The full upper estimate for one singular-size block, including larger pools. -/
theorem prefix_block_upper {I L : Type u} {e : I → ℕ → L}
    (hs : SparseSupport (fun i => Set.range (e i))) (hI : #I = Order.succ (#L))
    (hcf : (#L).ord.cof = ℵ₀) (hL : ℵ₀ < #L) (D : Set (List L))
    (hD : ℵ₀ ≤ #D) :
    #{i : I | InfHits (fun i n => prefixCode (e i) n) i D} ≤ spectrumF (#D) := by
  rcases lt_trichotomy (#D) (#L) with hlt | heq | hgt
  · exact prefix_hit_bound hs D hD hlt
  · calc
      _ ≤ #I := Cardinal.mk_set_le _
      _ = spectrumF (#D) := by rw [heq, hI]; simp [spectrumF, hcf, hL]
  · exact (Cardinal.mk_set_le _).trans (hI.trans_le ((Order.succ_le_of_lt hgt).trans (le_spectrumF _)))

end PullbackSpectrumMAD
