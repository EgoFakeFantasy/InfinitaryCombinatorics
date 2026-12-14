import InfinitaryCombinatorics.Forcing.CohenLocalization
import InfinitaryCombinatorics.Forcing.NameGT

/-! A slalom forbids at most h(n) codes at n. Assign one distinct
coordinate of the nth block to each forbidden code. Equality of the
packed response with that code entails a match at the assigned place. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace SlalomBlocks
open Localization
variable {B : Type} [CompleteBooleanAlgebra B] {h : ℕ → ℕ}

noncomputable def code (m : ℕ) : (Fin m → ℕ) → ℕ :=
  (Countable.exists_injective_nat (Fin m → ℕ)).choose

theorem injective (m) : Function.Injective (code m) :=
  (Countable.exists_injective_nat (Fin m → ℕ)).choose_spec

private theorem schedule (m) (s : Finset ℕ) (small : s.card ≤ m) :
    ∃ f : ℕ → ℕ, ∀ x : Fin m → ℕ, code m x ∈ s → ∃ j : Fin m, f j.val = x j := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let j (a : s) : Fin m := ⟨(e a).val,(e a).isLt.trans_le small⟩
  let d (a : s) := Function.invFun (code m) a.val (j a)
  refine ⟨Function.extend (fun a => (e a).val) d (fun _ => 0),fun x hx => ?_⟩
  let a : s := ⟨code m x,hx⟩
  refine ⟨j a,((Fin.val_injective.comp e.injective).extend_apply d (fun _ => 0) a).trans ?_⟩
  exact congrFun (Function.leftInverse_invFun (injective m) x) (j a)

noncomputable def assign (h : ℕ → ℕ) (n) (s : NatSlot h n) :=
  (schedule (h n) s.val s.property).choose

noncomputable def challenge (h : ℕ → ℕ) (v : ∀ n, NatSlot h n → B) (k a : ℕ) :=
  event (v k.unpair.1) (fun s => assign h k.unpair.1 s k.unpair.2 = a)

theorem valid {v : ∀ n, NatSlot h n → B} (hv : PartitionName v) :
    PartitionName (challenge h v) := by
  let u (k : ℕ) := v k.unpair.1
  have hu : PartitionName (A := fun k : ℕ => NatSlot h k.unpair.1) u :=
    ⟨fun k => hv.1 _,fun k => hv.2 _⟩
  exact hu.map (E := fun _ => ℕ) (fun k s => assign h k.unpair.1 s k.unpair.2)

theorem place (v : ∀ n, NatSlot h n → B) (n) (s : NatSlot h n) (j : ℕ) :
    v n s ≤ challenge h v (Nat.pair n j) (assign h n s j) := by
  have aux (p : ℕ × ℕ) (eq : p = (n,j)) :
      v n s ≤ event (v p.1) (fun t => assign h p.1 t p.2 = assign h n s j) := by
    subst p
    exact le_iSup_of_le s (le_iSup_of_le rfl le_rfl)
  exact aux _ (Nat.unpair_pair n j)

noncomputable def block (h : ℕ → ℕ) (w : ℕ → ℕ → B) (n) (x : Fin (h n) → ℕ) :=
  ⨅ j : Fin (h n), w (Nat.pair n j.val) (x j)

/-- Finite decisions suffice even for Boolean algebras that add reals. -/
theorem blocks (h : ℕ → ℕ) {w : ℕ → ℕ → B} (hw : PartitionName w) :
    PartitionName (block h w) := by
  constructor
  · intro n
    by_contra e
    have nz : (⨆ x, block h w n x)ᶜ ≠ ⊥ := by simpa using e
    have pick (F : Finset (Fin (h n))) : ∃ q ≤ (⨆ x, block h w n x)ᶜ, q ≠ ⊥ ∧
        ∃ x : Fin (h n) → ℕ, ∀ j ∈ F, q ≤ w (Nat.pair n j.val) (x j) := by
      induction F using Finset.induction_on with
      | empty => exact ⟨_,le_rfl,nz,fun _ => 0,by simp⟩
      | @insert i F hi ih =>
        obtain ⟨p,l,pos,x,hx⟩ := ih
        obtain ⟨a,ha⟩ := hw.possible pos (Nat.pair n i.val)
        refine ⟨_,inf_le_left.trans l,ha,Function.update x i a,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | mem
        · rw [Function.update_self]
          exact inf_le_right
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ mem))]
        exact inf_le_left.trans (hx j mem)
    obtain ⟨q,l,pos,x,hx⟩ := pick Finset.univ
    have m : q ≤ block h w n x := le_iInf fun j => hx j (Finset.mem_univ _)
    exact pos (bot_unique ((le_inf (m.trans (le_iSup _ x)) l).trans inf_compl_eq_bot.le))
  intro n x y ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact bot_unique ((inf_le_inf (iInf_le _ j) (iInf_le _ j)).trans (hw.2 _ _ _ hj).le)

noncomputable def pack (h : ℕ → ℕ) (w : ℕ → ℕ → B) :=
  mapName (E := fun _ => ℕ) (fun n => code (h n)) (block h w)

theorem packed (h : ℕ → ℕ) {w : ℕ → ℕ → B} (hw : PartitionName w) :
    PartitionName (pack h w) := (blocks h hw).map _

theorem compare (v : ∀ n, NatSlot h n → B) {w : ℕ → ℕ → B} (hw : PartitionName w) :
    tailValue different (challenge h v) w ≤ tailValue (avoided h) v (pack h w) := by
  refine iSup_mono fun k => le_iInf fun n => le_iInf fun hn =>
    le_iInf fun s => le_iInf fun a => le_iInf fun bad => ?_
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra nz
  obtain ⟨x,pos⟩ := (blocks h hw).possible nz n
  have e : code (h n) x = a :=
    event_of_compatible (T := fun t => code (h n) t = a) (blocks h hw) pos
      (inf_le_right.trans inf_le_right)
  have hit : code (h n) x ∈ s.val := e.symm ▸ (not_not.mp bad : a ∈ s.val)
  obtain ⟨j,eq⟩ := (schedule _ _ s.property).choose_spec x hit
  have l : k ≤ Nat.pair n j.val := hn.trans (Nat.left_le_pair _ _)
  have miss : ¬ different (Nat.pair n j.val) (assign h n s j.val) (x j) := fun h => h eq
  let z := challenge h v (Nat.pair n j.val) (assign h n s j.val) ⊓ w (Nat.pair n j.val) (x j)
  apply pos
  apply bot_unique
  refine le_trans (b := z ⊓ zᶜ) (le_inf (le_inf ?_ ?_) ?_) inf_compl_eq_bot.le
  · exact inf_le_left.trans (inf_le_right.trans (inf_le_left.trans (place v n s j.val)))
  · exact inf_le_right.trans (iInf_le _ j)
  exact inf_le_left.trans (inf_le_left.trans ((iInf_le _ (Nat.pair n j.val)).trans
    ((iInf_le _ l).trans ((iInf_le _ (assign h n s j.val)).trans
      ((iInf_le _ (x j)).trans (iInf_le _ miss))))))

theorem anti_le_ed (B : Type) [CompleteBooleanAlgebra B] (h : ℕ → ℕ) :
    NameGT PartitionName PartitionName (tailValue (B := B) (avoided h))
      PartitionName PartitionName (tailValue different) :=
  ⟨challenge h,pack h,fun _ => valid,fun _ => packed h,fun v _ _ hw => compare v hw⟩

end SlalomBlocks

end InfinitaryCombinatorics.Forcing
