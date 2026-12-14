import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.Forcing.Projection
import InfinitaryCombinatorics.Forcing.Reading

/-! Almost disjointness in complete Boolean algebras. The lower bound
constructs an infinite name orthogonal to every member of an arbitrary
countably infinite AD sequence. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {J : Type}

def ADNames (f : J → ℕ → B) : Prop :=
  (∀ j, InfiniteName (f j)) ∧ ∀ i j, i ≠ j → infiniteValue (f i ⊓ f j) = ⊥

def MADValue (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) : Prop :=
  (∃ (J : Type) (f : J → ℕ → B), Infinite J ∧ #J ≤ κ ∧ ADNames f ∧
    ∀ v, InfiniteName v → (⨅ j, (infiniteValue (v ⊓ f j))ᶜ) = ⊥) ∧
  ∀ (J : Type), Infinite J → #J < κ → ∀ f : J → ℕ → B, ADNames f →
    ∃ v, InfiniteName v ∧ ∀ j, infiniteValue (v ⊓ f j) = ⊥

theorem ground_ad [Nontrivial B] {A : Set (Set ℕ)} (ad : ADFamily A) :
    ADNames (fun a : A => checkSubset B a.val) := by
  refine ⟨fun a => infinite_check.mpr (ad.1 _ a.property),fun a b ne => ?_⟩
  have eq : checkSubset B a.val ⊓ checkSubset B b.val = checkSubset B (a.val ∩ b.val) := by
    funext n
    by_cases h : n ∈ a.val
    · by_cases k : n ∈ b.val
      · have both : n ∈ a.val ∩ b.val := ⟨h,k⟩
        simp [checkSubset,h,k,both]
      have out : n ∉ a.val ∩ b.val := fun l => k l.2
      simp [checkSubset,k,out]
    have out : n ∉ a.val ∩ b.val := fun l => h l.1
    simp [checkSubset,h,out]
  rw [eq]
  have fin := ad.2 _ a.property _ b.property (fun e => ne (Subtype.ext e))
  simpa only [meetValue,top_inf_eq] using (meetValue_finite (B := B) (v := ⊤) fin)

private theorem finite_sup (w : ℕ → ℕ → B) (F : Finset ℕ)
    (h : ∀ i ∈ F, infiniteValue (w i) = ⊥) : infiniteValue (⨆ i ∈ F, w i) = ⊥ := by
  induction F using Finset.induction_on with
  | empty => simp [infiniteValue]
  | @insert i F _ ih =>
    rw [Finset.iSup_insert]
    exact (infiniteValue_union _ _).trans (by rw [h i (Finset.mem_insert_self _ _),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),bot_sup_eq])

private theorem tail_choices {f : ℕ → ℕ → B} (ad : ADNames f) (n : ℕ) :
    ∃ v : ℕ → B, InfiniteName v ∧ ∀ i < n, ∀ m, v m ≤ (f i m)ᶜ := by
  let w (i : ℕ) := f n ⊓ f i
  have fin : infiniteValue (⨆ i ∈ Finset.range n, w i) = ⊥ :=
    finite_sup w _ (fun i hi => ad.2 n i (Finset.mem_range.mp hi).ne')
  let u := ⨆ i ∈ Finset.range n, w i
  let v (m) := f n m ⊓ (u m)ᶜ
  have sub : f n ≤ fun m => u m ⊔ v m := by
    intro m
    change f n m ≤ u m ⊔ (f n m ⊓ (u m)ᶜ)
    rw [sup_inf_left,sup_compl_eq_top,inf_top_eq]
    exact le_sup_right
  have hv := (infiniteValue_iff.mpr (ad.1 n)).ge.trans
    ((infiniteValue_mono sub).trans (infiniteValue_union u v).le)
  rw [show infiniteValue u = ⊥ from fin,bot_sup_eq] at hv
  refine ⟨v,infiniteValue_iff.mp (top_unique hv),fun i hi m => ?_⟩
  have le : w i ≤ u := le_iSup_of_le i (le_iSup_of_le (Finset.mem_range.mpr hi) le_rfl)
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  exact bot_unique ((le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
    (le m)) (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le)

theorem ADNames.diagonal {f : ℕ → ℕ → B} (h : ADNames f) :
    ∃ v, InfiniteName v ∧ ∀ i, infiniteValue (v ⊓ f i) = ⊥ := by
  choose x hx miss using tail_choices h
  let t (i m) := ⨆ _ : i ≤ m, x i m
  choose w l all anti using fun i => refine_cover (t i) (hx i i)
  have fin (i) : infiniteValue (w i) = ⊥ := by
    by_contra nz
    obtain ⟨m,pos⟩ := compatible_piece nz (show infiniteValue (w i) ≤ ⨆ m, w i m by
      rw [all]; exact le_top)
    obtain ⟨k,hk⟩ := compatible_piece pos (inf_le_left.trans (iInf_le _ (m+1)))
    obtain ⟨lt,hit⟩ := positive_inf_join hk
    exact hit (bot_unique ((inf_le_inf_right _ inf_le_right).trans
      (anti i m k (Nat.lt_of_succ_le lt).ne).le))
  let v m := ⨆ i, w i m
  refine ⟨v,fun k => top_unique ((all k).ge.trans (iSup_le fun m => ?_)),fun i => ?_⟩
  · by_cases le : k ≤ m
    · exact le_iSup_of_le m (le_iSup_of_le le (le_iSup (fun j => w j m) k))
    exact (l k m).trans (iSup_le fun h => (le h).elim)
  apply bot_unique
  refine (infiniteValue_mono (w := ⨆ j ∈ Finset.range (i+1), w j) ?_).trans
    (finite_sup w _ (fun j _ => fin j)).le
  intro m
  change (⨆ j, w j m) ⊓ f i m ≤ _
  rw [iSup_inf_eq]
  refine iSup_le fun j => ?_
  rcases lt_or_ge i j with lt | le
  · have bound : w j m ≤ (f i m)ᶜ := (l j m).trans (iSup_le fun _ => miss j i lt m)
    exact (inf_le_inf_right _ bound).trans (compl_inf_eq_bot.le.trans bot_le)
  have sub : w j ≤ ⨆ u ∈ Finset.range (i+1), w u :=
    le_iSup_of_le j (le_iSup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le le)) le_rfl)
  exact inf_le_left.trans (sub m)

theorem countable_ad_escape (inf : Infinite J) (small : #J < ℵ₁)
    (f : J → ℕ → B) (h : ADNames f) :
    ∃ v, InfiniteName v ∧ ∀ i, infiniteValue (v ⊓ f i) = ⊥ := by
  have size : #ℕ = #J := mk_nat.trans (le_antisymm
    (aleph0_le_mk_iff.mpr inf) (lt_aleph_one_iff.mp small))
  obtain ⟨e⟩ : Nonempty (ℕ ≃ J) := Cardinal.eq.mp size
  have ad : ADNames (f ∘ e) :=
    ⟨fun i => h.1 _,fun i j ne => h.2 _ _ (e.injective.ne ne)⟩
  obtain ⟨v,hv,m⟩ := ad.diagonal
  refine ⟨v,hv,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := e.surjective i
  exact m n


end InfinitaryCombinatorics.Forcing
