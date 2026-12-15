import InfinitaryCombinatorics.Forcing.MadBoundingFans

/-!
# A tree of possible directions in the ground model

Guzmán, *There is a ⁺-Ramsey MAD family*, Lemma 35. When no live cone
can become terminal, apply bounding once to all addresses, not just one
branch. Keep only the live addresses in a finitely branching ground
tree. A previous application of bounding prevents long live nodes of
any earlier member. Thus this tree can be used either as a new witness
or as the reference tree in the near case.
-/
namespace InfinitaryCombinatorics.Forcing.MadBounding
open Set MADTheory MADTheory.BranchFans MadMiller

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → B} {A : Set (Set ℕ)}
  {s t : List ℕ} {a : Set ℕ} {d : ℕ → ℕ}

def allowed (d : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | i :: s => allowed d s ∧ i ≤ d (enc s)

theorem allowed_down (h : allowed d t) (l : s <:+ t) : allowed d s := by
  obtain ⟨r,rfl⟩ := l
  induction r with
  | nil => exact h
  | cons i u ih => exact ih h.1

theorem level_finite (d : ℕ → ℕ) (n : ℕ) :
    {t : List ℕ | allowed d t ∧ t.length = n}.Finite := by
  induction n with
  | zero =>
    refine (finite_singleton ([] : List ℕ)).subset fun t h => ?_
    exact List.eq_nil_of_length_eq_zero h.2
  | succ n ih =>
    refine (ih.biUnion fun s _ => (finite_Iic (d (enc s))).image
      (fun i => i :: s)).subset ?_
    intro t ht
    obtain ⟨h,e⟩ := ht
    cases t with
    | nil => simp at e
    | cons i s =>
      exact mem_iUnion₂.mpr ⟨s,⟨h.1,Nat.succ.inj e⟩,i,h.2,rfl⟩

def core (p : B) (v : ℕ → B) (d : ℕ → ℕ) : Set ℕ :=
  {j | allowed d (enc.symm j) ∧ p ⊓ live v (enc.symm j) ≠ ⊥}

theorem absorbs_core (p : B) (v : ℕ → B) (d) : Absorbs (core p v d) := by
  intro x hi
  rintro _ ⟨n,rfl⟩
  obtain ⟨j,⟨⟨ok,l⟩,hj⟩,h⟩ := hi.exists_notMem_finite (ray_cone x n)
  have sub : path x n <:+ enc.symm j := Classical.byContradiction fun e => h ⟨hj,e⟩
  change allowed d (enc.symm (enc _)) ∧ p ⊓ live v (enc.symm (enc _)) ≠ ⊥
  rw [Equiv.symm_apply_apply]
  exact ⟨allowed_down ok sub,fun e => l
    (bot_unique ((inf_le_inf_left _ (live_mono sub)).trans_eq e))⟩

theorem core_finite (d : ℕ → ℕ) {n : ℕ} (h : p ⊓ meetValue v (near a n) = ⊥) :
    (core p v d ∩ a).Finite := by
  refine (((finite_Iio n).biUnion fun m _ => level_finite d m).image enc).subset ?_
  rintro j ⟨⟨ok,l⟩,hj⟩
  refine ⟨enc.symm j,mem_iUnion₂.mpr ⟨_,mem_Iio.mpr (lt_of_not_ge ?_),ok,rfl⟩,enc.apply_symm_apply _⟩
  intro ht
  have sub : BranchFans.cone (enc.symm j) ⊆ near a n :=
    fun _ hk => ⟨enc.symm j,by rwa [Equiv.apply_symm_apply],ht,hk⟩
  exact l (bot_unique ((inf_le_inf_left _ (meetValue_mono sub)).trans_eq h))

/-- Bound the possible direct successors simultaneously at all addresses. -/
theorem finite_step (hb : OmegaBounding B) (hp : p ≠ ⊥)
    (h : ∀ t, p ⊓ live v t ≤ ⨆ k, live v (k :: t)) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ d : ℕ → ℕ, ∀ t,
      q ⊓ live v t ≤ ⨆ k ≤ d (enc t), live v (k :: t) := by
  let e (i k : ℕ) := live v (k :: enc.symm i) ⊔ (live v (enc.symm i))ᶜ
  have join (i) : p ≤ ⨆ k, e i k := by
    refine (sup_inf_inf_compl (x := p) (y := live v (enc.symm i))).ge.trans ?_
    exact sup_le ((h _).trans (iSup_mono fun _ => le_sup_left))
      (le_iSup_of_le 0 (inf_le_right.trans le_sup_right))
  obtain ⟨q,l,nz,d,hd⟩ := clip hb hp e join
  refine ⟨q,l,nz,d,fun t => ?_⟩
  have b := hd (enc t)
  simp only [e,Equiv.symm_apply_apply] at b
  refine (inf_le_inf_right _ b).trans ?_
  rw [iSup_inf_eq]
  refine iSup_le fun k => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hk => le_iSup_of_le k (le_iSup_of_le hk ?_)
  rw [inf_sup_right,compl_inf_eq_bot,sup_bot_eq]
  exact inf_le_left

theorem reach (inf : p ≤ infiniteValue v)
    (step : ∀ t, p ⊓ live v t ≤ ⨆ k ≤ d (enc t), live v (k :: t)) (n : ℕ) :
    p ≤ ⨆ t : List ℕ, ⨆ _ : allowed d t ∧ t.length = n, live v t := by
  induction n with
  | zero =>
    exact le_iSup_of_le [] (le_iSup_of_le ⟨trivial,rfl⟩ (by rwa [live_root]))
  | succ n ih =>
    refine (le_inf le_rfl ih).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun t => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun ht => (step t).trans (iSup_le fun k => iSup_le fun hk => ?_)
    exact le_iSup_of_le (k :: t)
      (le_iSup_of_le ⟨⟨ht.1,hk⟩,congrArg Nat.succ ht.2⟩ le_rfl)

theorem near_core (inf : p ≤ infiniteValue v)
    (step : ∀ t, p ⊓ live v t ≤ ⨆ k ≤ d (enc t), live v (k :: t)) (n : ℕ) :
    p ≤ meetValue v (near (core p v d) n) := by
  refine (le_inf le_rfl (reach inf step n)).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun t => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun ht => ?_
  by_cases e : p ⊓ live v t = ⊥
  · exact e.le.trans bot_le
  have mem : enc t ∈ core p v d := by
    change allowed d (enc.symm (enc _)) ∧ p ⊓ live v (enc.symm (enc _)) ≠ ⊥
    rw [Equiv.symm_apply_apply]
    exact ⟨ht.1,e⟩
  exact inf_le_right.trans (meetValue_mono (fun j hj => ⟨t,mem,ht.2.ge,hj⟩ :
    BranchFans.cone t ⊆ near (core p v d) n))

end InfinitaryCombinatorics.Forcing.MadBounding
