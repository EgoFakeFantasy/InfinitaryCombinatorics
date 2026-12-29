import Formalizations.PullbackSpectrumMAD.IndexTable

/-! Disjoint block sum and integer-column tagging for the complete classical table. -/
noncomputable section
open Set Cardinal
open scoped Cardinal

namespace PullbackSpectrumMAD

def shiftEntry {I L : Type} (t : I → ℤ → L) (a : I × ℤ) (n : ℕ) : L :=
  t a.1 ((n : ℤ) - a.2)

structure SpectrumTable where
  I : Type
  L : Type
  index_le : #I ≤ 𝔠
  label_le : #L ≤ 𝔠
  label_infinite : Infinite L
  entry : I → ℤ → L
  upper : ∀ D : Set L, ℵ₀ ≤ #D →
    #{a : I × ℤ | InfHits (shiftEntry entry) a D} ≤ spectrumF (#D)
  eventually_ne : ∀ a b : I × ℤ, a ≠ b →
    ∃ N : ℕ, ∀ n, N ≤ n → shiftEntry entry a n ≠ shiftEntry entry b n
  jump : ∀ μ : Cardinal.{0}, ℵ₀ < μ → μ < 𝔠 → μ.ord.cof = ℵ₀ →
    ∃ D : Set L, #D ≤ μ ∧ Order.succ μ ≤
      #{i : I | ∀ n : ℕ, entry i (n : ℤ) ∈ D}
  finiteTest : ∃ l : L, ∀ F : Finset ℕ, 𝔠 ≤
    #{i : I | ∀ n ∈ F, entry i (n : ℤ) = l}

private def BaseBlock := {b : (𝔠 : Cardinal.{0}).ord.ToType //
  let μ := b.toOrd.val.card
  ℵ₀ < μ ∧ μ.ord.cof = ℵ₀}

private def blockCard (b : BaseBlock) : Cardinal.{0} := b.val.toOrd.val.card
private theorem block_big (b : BaseBlock) : ℵ₀ < blockCard b := b.property.1
private theorem block_cf (b : BaseBlock) : (blockCard b).ord.cof = ℵ₀ := b.property.2
private theorem block_small (b : BaseBlock) : blockCard b < 𝔠 :=
  Cardinal.lt_ord.mp b.val.toOrd.property
private theorem block_exists {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) (hlt : μ < 𝔠)
    (hcf : μ.ord.cof = ℵ₀) : ∃ b : BaseBlock, blockCard b = μ := by
  let a : (𝔠 : Cardinal.{0}).ord.ToType := Ordinal.ToType.mk ⟨μ.ord, Cardinal.ord_lt_ord.mpr hlt⟩
  have ha : a.toOrd.val.card = μ := by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨μ.ord, _⟩)).val.card = μ
    rw [OrderIso.symm_apply_apply]
    exact Cardinal.card_ord μ
  exact ⟨⟨a, by simp [ha, hμ, hcf]⟩, ha⟩

private def BlockI (b : BaseBlock) := Quotient.out ((Order.succ (blockCard b)) : Cardinal.{0})
private def BlockL (b : BaseBlock) := Quotient.out (blockCard b)
private def BigI := (Sigma BlockI) ⊕ (ℕ × Quotient.out (𝔠 : Cardinal.{0}))
private def BigL := ((Sigma BlockL) × ℤ) ⊕ (Unit ⊕ (ℤ × (ℕ × Quotient.out (𝔠 : Cardinal.{0}))))

private theorem mk_sigma_le_of_bound {B : Type} {F : B → Type} {θ : Cardinal.{0}}
    (hθ : ℵ₀ ≤ θ) (hB : #B ≤ θ) (hF : ∀ b, #(F b) ≤ θ) : #(Sigma F) ≤ θ := by
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : B => θ) := Cardinal.sum_le_sum _ _ hF
    _ = #B * θ := by rw [Cardinal.sum_const]; simp
    _ ≤ max (max #B θ) ℵ₀ := Cardinal.mul_le_max _ _
    _ = θ := by rw [max_eq_right hB, max_eq_left hθ]

private theorem baseBlock_card : #BaseBlock ≤ 𝔠 := by
  calc
    #BaseBlock ≤ #((𝔠 : Cardinal.{0}).ord.ToType) := Cardinal.mk_le_of_injective (f := fun b : BaseBlock => b.val) Subtype.val_injective
    _ = 𝔠 := by rw [Cardinal.mk_toType, Cardinal.card_ord]

private theorem bigI_card : #BigI ≤ 𝔠 := by
  have h₁ : #(Sigma BlockI) ≤ 𝔠 :=
    mk_sigma_le_of_bound Cardinal.aleph0_lt_continuum.le baseBlock_card
      (fun b => (Cardinal.mk_out _).trans_le (Order.succ_le_of_lt (block_small b)))
  have h₂ : #(ℕ × Quotient.out (𝔠 : Cardinal.{0})) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.mk_out]
    simp [Cardinal.aleph0_mul_eq Cardinal.aleph0_lt_continuum.le]
  simp only [BigI, Cardinal.mk_sum, Cardinal.lift_id]
  exact (add_le_add h₁ h₂).trans_eq (Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le)

private theorem bigL_card : #BigL ≤ 𝔠 := by
  have h₁ : #(Sigma BlockL) ≤ 𝔠 :=
    mk_sigma_le_of_bound Cardinal.aleph0_lt_continuum.le baseBlock_card
      (fun b => (Cardinal.mk_out _).trans_le (block_small b).le)
  have hi : #ℤ ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  have h₂ : #((Sigma BlockL) × ℤ) ≤ 𝔠 := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (Cardinal.mul_le_max _ _).trans (max_le (max_le h₁ hi) Cardinal.aleph0_lt_continuum.le)
  have h₃ : #(ℕ × Quotient.out (𝔠 : Cardinal.{0})) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.mk_out]
    simp [Cardinal.aleph0_mul_eq Cardinal.aleph0_lt_continuum.le]
  have h₄ : #(ℤ × (ℕ × Quotient.out (𝔠 : Cardinal.{0}))) ≤ 𝔠 := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (Cardinal.mul_le_max _ _).trans (max_le (max_le hi h₃) Cardinal.aleph0_lt_continuum.le)
  have hUnit : #Unit ≤ (𝔠 : Cardinal.{0}) := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  simp only [BigL, Cardinal.mk_sum, Cardinal.lift_id]
  have hadd := Cardinal.add_eq_self Cardinal.aleph0_lt_continuum.le
  exact (add_le_add h₂ ((add_le_add hUnit h₄).trans_eq hadd)).trans_eq hadd

private theorem bigL_infinite : Infinite BigL := by
  let X := Quotient.out (𝔠 : Cardinal.{0})
  have hX : ℵ₀ ≤ #X := (Cardinal.mk_out _).symm ▸ Cardinal.aleph0_lt_continuum.le
  let : Infinite X := Cardinal.aleph0_le_mk_iff.mp hX
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let q : ℕ → BigL := fun n => Sum.inr (Sum.inr ((n:ℤ),(0,x)))
  have hq : Function.Injective q := by
    intro a b h
    have he := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))
    exact Int.ofNat_inj.mp he
  exact Infinite.of_injective q hq

private def TableData := ∀ b : BaseBlock, BlockTable (BlockI b) (BlockL b)
private def bigEntry (T : TableData) : BigI → ℤ → BigL
  | Sum.inl i, j => Sum.inl (⟨i.1, (T i.1).entry i.2 j.toNat⟩, j)
  | Sum.inr i, j => if j ≤ (i.1 : ℤ) then Sum.inr (Sum.inl ())
      else Sum.inr (Sum.inr (j, i))

private def blockProjection (b : BaseBlock) (D : Set BigL) : Set (BlockL b) :=
  {l | ∃ j : ℤ, Sum.inl (⟨b, l⟩, j) ∈ D}

private theorem blockProjection_card (b : BaseBlock) (D : Set BigL) :
    #(blockProjection b D) ≤ #D := by
  classical
  choose j hj using (fun l : blockProjection b D => l.property)
  let q : blockProjection b D → D := fun l => ⟨Sum.inl (⟨b, l⟩, j l), hj l⟩
  have hq : Function.Injective q := by
    intro a b' h
    have he : (Sum.inl (⟨b, a.val⟩, j a) : BigL) =
        Sum.inl (⟨b, b'.val⟩, j b') := congrArg (fun x : D => x.val) h
    have he' := congrArg Prod.fst (Sum.inl.inj he)
    exact Subtype.ext (heq_iff_eq.mp (Sigma.mk.inj_iff.mp he').2)
  exact Cardinal.mk_le_of_injective hq

private theorem shift_block_hit (T : TableData) (D : Set BigL) (b : BaseBlock)
    (i : BlockI b) (k : ℤ)
    (h : InfHits (shiftEntry (bigEntry T)) (Sum.inl ⟨b, i⟩, k) D) :
    InfHits (T b).entry i (blockProjection b D) := by
  intro N
  obtain ⟨n, hn, hmem⟩ := h (N + k.toNat)
  have hj : N ≤ ((n : ℤ)-k).toNat := by omega
  exact ⟨((n : ℤ)-k).toNat, hj, ⟨(n : ℤ)-k, hmem⟩⟩

private theorem shift_block_hits_card (T : TableData) (D : Set BigL) (hD : ℵ₀ ≤ #D)
    (b : BaseBlock) (k : ℤ) :
    #{i : BlockI b | InfHits (shiftEntry (bigEntry T)) (Sum.inl ⟨b, i⟩, k) D}
      ≤ spectrumF (#D) := by
  let V := blockProjection b D
  let θ := max ℵ₀ (#V)
  have hθ : ℵ₀ ≤ θ := le_max_left _ _
  have hθD : θ ≤ #D := max_le hD (blockProjection_card b D)
  have hθL : θ ≤ #(BlockL b) := max_le
    ((block_big b).le.trans_eq (Cardinal.mk_out _).symm) (Cardinal.mk_set_le _)
  obtain ⟨E, hVE, hE⟩ := enlarge_card hθ (le_max_right _ _) hθL
  have hsub : {i : BlockI b | InfHits (shiftEntry (bigEntry T)) (Sum.inl ⟨b, i⟩, k) D}
      ⊆ {i : BlockI b | InfHits (T b).entry i E} := by
    intro i hi N
    obtain ⟨n, hn, hmem⟩ := shift_block_hit T D b i k hi N
    exact ⟨n, hn, hVE hmem⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans
    (((T b).upper E (hE.symm ▸ hθ)).trans (hE ▸ spectrumF_mono hθD))

private def Present (D : Set BigL) := {b : BaseBlock // (blockProjection b D).Nonempty}

private theorem present_card (D : Set BigL) : #(Present D) ≤ #D := by
  classical
  choose l hl using (fun b : Present D => b.property)
  choose j hj using hl
  let q : Present D → D := fun b => ⟨Sum.inl (⟨b.val, l b⟩, j b), hj b⟩
  have hq : Function.Injective q := by
    intro a b h
    have he : (Sum.inl (⟨a.val, l a⟩, j a) : BigL) =
        Sum.inl (⟨b.val, l b⟩, j b) := congrArg (fun x : D => x.val) h
    exact Subtype.ext (congrArg (fun x : Sigma BlockL => x.1) (congrArg Prod.fst (Sum.inl.inj he)))
  exact Cardinal.mk_le_of_injective hq

private def blockHitSet (T : TableData) (D : Set BigL) (b : BaseBlock) (k : ℤ) :
    Set (BigI × ℤ) :=
  (fun i : BlockI b => (Sum.inl ⟨b,i⟩,k)) ''
    {i | InfHits (shiftEntry (bigEntry T)) (Sum.inl ⟨b,i⟩,k) D}

private def extraHitSet (T : TableData) (D : Set BigL) (k : ℤ) : Set (BigI × ℤ) :=
  (fun i : ℕ × Quotient.out (𝔠 : Cardinal.{0}) => (Sum.inr i,k)) ''
    {i | InfHits (shiftEntry (bigEntry T)) (Sum.inr i,k) D}

private theorem extraHit_card (T : TableData) (D : Set BigL) (k : ℤ) :
    #(extraHitSet T D k) ≤ #D := by
  classical
  let X : Set (ℕ × Quotient.out (𝔠 : Cardinal.{0})) :=
    {i | InfHits (shiftEntry (bigEntry T)) (Sum.inr i,k) D}
  have hh : ∀ i : X, ∃ j : ℤ, Sum.inr (Sum.inr (j, i.val)) ∈ D := by
    intro i
    obtain ⟨n, hn, hmem⟩ := i.property (i.val.1 + k.toNat + 1)
    have hgt : (i.val.1 : ℤ) < (n : ℤ)-k := by omega
    refine ⟨(n : ℤ)-k, ?_⟩
    change (if (n : ℤ)-k ≤ (i.val.1 : ℤ) then (Sum.inr (Sum.inl ()) : BigL) else Sum.inr (Sum.inr ((n : ℤ)-k, i.val))) ∈ D at hmem
    rw [ite_eq_right (not_le_of_gt hgt)] at hmem
    exact hmem
  choose j hj using hh
  let q : X → D := fun i => ⟨Sum.inr (Sum.inr (j i, i.val)), hj i⟩
  have hq : Function.Injective q := by
    intro a b h
    have he : (Sum.inr (Sum.inr (j a, a.val)) : BigL) =
        Sum.inr (Sum.inr (j b, b.val)) := congrArg (fun x : D => x.val) h
    exact Subtype.ext (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj he)))
  exact Cardinal.mk_image_le.trans (Cardinal.mk_le_of_injective hq)

private theorem bigEntry_upper (T : TableData) (D : Set BigL) (hD : ℵ₀ ≤ #D) :
    #{a : BigI × ℤ | InfHits (shiftEntry (bigEntry T)) a D} ≤ spectrumF (#D) := by
  classical
  let θ := spectrumF (#D)
  have hθ : ℵ₀ ≤ θ := hD.trans (le_spectrumF _)
  let V : Present D × ℤ → Set (BigI × ℤ) := fun bk => blockHitSet T D bk.1.val bk.2
  let E : ℤ → Set (BigI × ℤ) := extraHitSet T D
  have hIndex : #(Present D × ℤ) ≤ θ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (Cardinal.mul_le_max _ _).trans
      (max_le (max_le ((present_card D).trans (le_spectrumF _))
        (Cardinal.mk_le_aleph0.trans hθ)) hθ)
  have hV : #(⋃ bk, V bk) ≤ θ :=
    mk_iUnion_le_of_bound hθ hIndex
      (fun bk => Cardinal.mk_image_le.trans (shift_block_hits_card T D hD bk.1.val bk.2))
  have hE : #(⋃ k, E k) ≤ θ :=
    mk_iUnion_le_of_bound hθ (Cardinal.mk_le_aleph0.trans hθ)
      (fun k => (extraHit_card T D k).trans (le_spectrumF _))
  have hsub : {a : BigI × ℤ | InfHits (shiftEntry (bigEntry T)) a D} ⊆
      (⋃ bk, V bk) ∪ (⋃ k, E k) := by
    rintro ⟨a,k⟩ ha
    cases a with
    | inl ai =>
      obtain ⟨n, _, hmem⟩ := ha 0
      let b : Present D := ⟨ai.1, ⟨(T ai.1).entry ai.2 ((n : ℤ)-k).toNat,
        ⟨(n : ℤ)-k, hmem⟩⟩⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨(b,k), ⟨ai.2, ha, rfl⟩⟩)
    | inr ai => exact Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨ai,ha,rfl⟩⟩)
  calc
    _ ≤ #((⋃ bk, V bk) ∪ (⋃ k, E k) : Set (BigI × ℤ)) :=
      Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(⋃ bk, V bk) + #(⋃ k, E k) := Cardinal.mk_union_le _ _
    _ ≤ θ + θ := add_le_add hV hE
    _ = θ := Cardinal.add_eq_self hθ

private theorem bigEntry_eventually_ne (T : TableData) (a b : BigI × ℤ) (hab : a ≠ b) :
    ∃ N : ℕ, ∀ n, N ≤ n → shiftEntry (bigEntry T) a n ≠ shiftEntry (bigEntry T) b n := by
  classical
  rcases a with ⟨a,k⟩
  rcases b with ⟨b,l⟩
  rcases a with a | a <;> rcases b with b | b
  · rcases a with ⟨ba,ia⟩
    rcases b with ⟨bb,ib⟩
    by_cases hk : k = l
    · subst l
      by_cases hb : ba = bb
      · subst bb
        have hi : ia ≠ ib := by
          intro he
          subst ib
          exact hab rfl
        obtain ⟨N,hN⟩ := (T ba).eventually_ne ia ib hi
        refine ⟨N+k.toNat, fun n hn he => ?_⟩
        have hidx : N ≤ ((n : ℤ)-k).toNat := by omega
        have hEq : ((T ba).entry ia ((n : ℤ)-k).toNat) =
            ((T ba).entry ib ((n : ℤ)-k).toNat) :=
          heq_iff_eq.mp (Sigma.mk.inj_iff.mp (congrArg Prod.fst (Sum.inl.inj he))).2
        exact hN _ hidx hEq
      · refine ⟨0, fun n hn he => hb ?_⟩
        exact congrArg (fun x : Sigma BlockL => x.1) (congrArg Prod.fst (Sum.inl.inj he))
    · refine ⟨0, fun n hn he => hk ?_⟩
      have hEq : (n : ℤ)-k = (n : ℤ)-l := congrArg Prod.snd (Sum.inl.inj he)
      omega
  · refine ⟨0, fun n _ he => ?_⟩
    simp only [shiftEntry, bigEntry] at he
    by_cases hh : (n : ℤ)-l ≤ (b.1 : ℤ) <;> simp [hh] at he
  · refine ⟨0, fun n _ he => ?_⟩
    simp only [shiftEntry, bigEntry] at he
    by_cases hh : (n : ℤ)-k ≤ (a.1 : ℤ) <;> simp [hh] at he
  · refine ⟨a.1+k.toNat+b.1+l.toNat+1, fun n hn he => ?_⟩
    have ha : (a.1 : ℤ) < (n : ℤ)-k := by omega
    have hb : (b.1 : ℤ) < (n : ℤ)-l := by omega
    change (if (n:ℤ)-k ≤ (a.1:ℤ) then (Sum.inr (Sum.inl ()) : BigL) else Sum.inr (Sum.inr ((n:ℤ)-k,a))) =
      (if (n:ℤ)-l ≤ (b.1:ℤ) then (Sum.inr (Sum.inl ()) : BigL) else Sum.inr (Sum.inr ((n:ℤ)-l,b))) at he
    rw [ite_eq_right (not_le_of_gt ha),ite_eq_right (not_le_of_gt hb)] at he
    have hEq := Sum.inr.inj (Sum.inr.inj he)
    have hk : k=l := by
      have h := congrArg Prod.fst hEq
      omega
    have hi : a = b := congrArg Prod.snd hEq
    exact hab (by rw [hk,hi])

private theorem bigEntry_jump (T : TableData) {μ : Cardinal.{0}} (hμ : ℵ₀ < μ)
    (hlt : μ < 𝔠) (hcf : μ.ord.cof = ℵ₀) :
    ∃ D : Set BigL, #D ≤ μ ∧ Order.succ μ ≤
      #{i : BigI | ∀ n : ℕ, bigEntry T i (n : ℤ) ∈ D} := by
  obtain ⟨b,hb⟩ := block_exists hμ hlt hcf
  let q : BlockL b × ℤ → BigL := fun (l,j) => Sum.inl (⟨b,l⟩,j)
  let D : Set BigL := Set.range q
  have hL : #(BlockL b) = μ := (Cardinal.mk_out _).trans hb
  have hD : #D ≤ μ := Cardinal.mk_range_le.trans (by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, hL]
    exact (Cardinal.mul_le_max _ _).trans (max_le
      (max_le le_rfl (Cardinal.mk_le_aleph0.trans hμ.le)) hμ.le))
  let emb : BlockI b → {i : BigI | ∀ n : ℕ, bigEntry T i (n : ℤ) ∈ D} :=
    fun i => ⟨Sum.inl ⟨b,i⟩, fun n => ⟨((T b).entry i n, (n : ℤ)), rfl⟩⟩
  have hemb : Function.Injective emb := by
    intro x y h
    have he := Sum.inl.inj (congrArg (fun i => i.val) h)
    exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp he).2
  have hI : #(BlockI b) = Order.succ μ := by
    rw [BlockI, Cardinal.mk_out, hb]
  exact ⟨D,hD,hI.symm.trans_le (Cardinal.mk_le_of_injective hemb)⟩

private theorem bigEntry_finiteTest (T : TableData) :
    ∃ l : BigL, ∀ F : Finset ℕ, 𝔠 ≤ #{i : BigI | ∀ n ∈ F, bigEntry T i (n : ℤ) = l} := by
  let l : BigL := Sum.inr (Sum.inl ())
  refine ⟨l, ?_⟩
  intro F
  let m := F.sup id
  let X := Quotient.out (𝔠 : Cardinal.{0})
  let q : X → {i : BigI | ∀ n ∈ F, bigEntry T i (n : ℤ) = l} :=
    fun x => ⟨Sum.inr (m,x), by
      intro n hn
      have hnm : n ≤ m := Finset.le_sup (f := id) hn
      change (if (n:ℤ) ≤ (m:ℤ) then (Sum.inr (Sum.inl ()) : BigL)
        else Sum.inr (Sum.inr ((n:ℤ),(m,x)))) = l
      rw [ite_eq_left (Int.ofNat_le.mpr hnm)]⟩
  have hq : Function.Injective q := by
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj (congrArg (fun i => i.val) h))
  exact (Cardinal.mk_out _).symm.trans_le (Cardinal.mk_le_of_injective hq)

private def tableFromData (T : TableData) : SpectrumTable :=
  ⟨BigI,BigL,bigI_card,bigL_card,bigL_infinite,bigEntry T,bigEntry_upper T,
    bigEntry_eventually_ne T,(fun _ => bigEntry_jump T),bigEntry_finiteTest T⟩

/-- The stronger jump conclusion (4), with a designated family of unshifted rows. -/
def SeparatedJump (T : SpectrumTable) : Prop :=
  ∀ μ : Cardinal.{0}, ℵ₀ < μ → μ < 𝔠 → μ.ord.cof = ℵ₀ →
    ∃ D : Set T.L, #D = μ ∧ ∃ X : Set T.I, #X = Order.succ μ ∧
      (∀ i ∈ X, ∀ n : ℕ, T.entry i (n : ℤ) ∈ D) ∧
      ∀ Y : Set T.I, Y ⊆ X → #Y ≤ μ → ∃ N : Y → ℕ,
        ∀ a b : Y, a ≠ b → ∀ n, N a ≤ n → N b ≤ n →
          T.entry a (n : ℤ) ≠ T.entry b (n : ℤ)

private theorem tableFromData_separatedJump (T : TableData)
    (hT : ∀ b, TailADS (T b).entry) : SeparatedJump (tableFromData T) := by
  classical
  intro μ hμ hlt hcf
  obtain ⟨b,hb⟩ := block_exists hμ hlt hcf
  let q : BlockL b × ℤ → BigL := fun (l,j) => Sum.inl (⟨b,l⟩,j)
  let D : Set BigL := Set.range q
  have hq : Function.Injective q := by
    intro a b' h
    have he := Sum.inl.inj h
    have hf : a.1=b'.1 := heq_iff_eq.mp (Sigma.mk.inj_iff.mp (congrArg Prod.fst he)).2
    exact Prod.ext hf (congrArg (fun p : (Sigma BlockL) × ℤ => p.2) he)
  have hL : #(BlockL b) = μ := (Cardinal.mk_out _).trans hb
  have hD : #D = μ := by
    change #(Set.range q) = μ
    rw [ Cardinal.mk_range_eq q hq,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,hL,Cardinal.mk_int]
    exact Cardinal.mul_aleph0_eq hμ.le
  let emb : BlockI b → BigI := fun i => Sum.inl ⟨b,i⟩
  have hemb : Function.Injective emb := fun x y h =>
    heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2
  let X : Set BigI := Set.range emb
  have hX : #X = Order.succ μ := by
    change #(Set.range emb) = Order.succ μ
    rw [Cardinal.mk_range_eq emb hemb,BlockI,Cardinal.mk_out,hb]
  refine ⟨D,hD,X,hX,?_,?_⟩
  · intro a ha n
    obtain ⟨i,rfl⟩ := ha
    exact ⟨((T b).entry i n,(n:ℤ)),rfl⟩
  · intro Y hYX hY
    change Set BigI at Y
    change Y ⊆ X at hYX
    choose rep hrep using (fun y : Y => hYX y.property)
    let Z : Set (BlockI b) := Set.range rep
    have hZ : #Z ≤ #(BlockL b) := Cardinal.mk_range_le.trans (hY.trans_eq hL.symm)
    obtain ⟨N,hN⟩ := (hT b).2 Z hZ
    let r : Y → Z := fun y => ⟨rep y,⟨y,rfl⟩⟩
    refine ⟨fun y => N (r y),?_⟩
    intro a c hac n ha hc heq
    have hne : r a ≠ r c := by
      intro he
      have hRep : rep a = rep c := congrArg (fun z : Z => z.val) he
      have hA : emb (rep a) = a.val := hrep a
      have hC : emb (rep c) = c.val := hrep c
      exact hac (Subtype.ext (hA.symm.trans ((congrArg emb hRep).trans hC)))
    change bigEntry T a.val (n:ℤ) = bigEntry T c.val (n:ℤ) at heq
    rw [← hrep a,← hrep c] at heq
    have he : (T b).entry (rep a) n = (T b).entry (rep c) n :=
      heq_iff_eq.mp (Sigma.mk.inj_iff.mp (congrArg Prod.fst (Sum.inl.inj heq))).2
    exact hN (r a) (r c) hne n n ha hc he

/-- The hereditary tail separation version of the table follows from ADS input
without going through finite-prefix reconstruction. -/
theorem spectrumTable_of_all_ADS
    (hADS : ∀ μ : Cardinal.{0}, ℵ₀ < μ → μ < 𝔠 → μ.ord.cof = ℵ₀ → IndexADS μ) :
    ∃ T : SpectrumTable, SeparatedJump T := by
  classical
  have hE : ∀ b : BaseBlock, ∃ e : BlockI b → ℕ → BlockL b, TailADS e :=
    fun b => hADS _ (block_big b) (block_small b) (block_cf b)
  choose e he using hE
  let T : TableData := fun b => blockTable_of_ADS (he b)
    ((Cardinal.mk_out _).symm ▸ block_big b) ((Cardinal.mk_out _).symm ▸ block_cf b)
    (by rw [BlockI,BlockL,Cardinal.mk_out,Cardinal.mk_out])
  exact ⟨tableFromData T,tableFromData_separatedJump T he⟩

/-- The manuscript's whole ZFC index-table construction, with all shifts and finite tests. -/
theorem spectrumTable_of_all_indexS
    (hS : ∀ μ : Cardinal.{0}, ℵ₀ < μ → μ < 𝔠 → μ.ord.cof = ℵ₀ → IndexS μ) :
    Nonempty SpectrumTable := by
  classical
  let T : TableData := fun b => Classical.choice (indexS_block_table (block_big b)
    (block_cf b) (hS _ (block_big b) (block_small b) (block_cf b)))
  exact ⟨tableFromData T⟩

/-- Cardinal arithmetic into the concrete Cantor space needed by the realization. -/
theorem realCode_embedding (X : Type) (h : #X ≤ 𝔠) :
    Nonempty (X ↪ (ℕ → Bool)) := by
  apply (Cardinal.le_def _ _).mp
  have hc : #(ℕ → Bool) = (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
    simp only [Cardinal.lift_id, Cardinal.two_power_aleph0]
  exact h.trans_eq hc.symm

end PullbackSpectrumMAD
