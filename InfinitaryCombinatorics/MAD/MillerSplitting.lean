import InfinitaryCombinatorics.MAD.MillerColor

/-!
# Simultaneous tree and positive splitting

Guzmán, *There is a ⁺-Ramsey MAD family*, Definition 19 and
Proposition 20. The chosen sequence also supports the earlier
tagged positive-set construction. The two subtrees need not coincide.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey
open Set Cardinal Invariants Forcing.MadMiller

def TreeSplitting (S : Set (Set ℕ)) : Prop :=
  ∀ p : Chart, ∃ a ∈ S, ∀ b, p.Can (side a b)

variable {S : Set (Set ℕ)}

theorem TreeSplitting.splitting (h : TreeSplitting S) : R0.Splitting S := by
  intro X hx
  have ex : Chart.full.Can X := Chart.accepts (fun _ => hx)
  obtain ⟨p,_,hp⟩ := ex
  obtain ⟨a,ha,c⟩ := h p
  refine ⟨a,ha,(split_sides _ _).mpr fun b => ?_⟩
  obtain ⟨q,l,k⟩ := c b
  exact Chart.Uniform.infinite (p := q) (a := X ∩ side a b)
    fun s i => ⟨l.uniform hp s i,k s i⟩

theorem tree_of_omega (h : OmegaSplitting S) : TreeSplitting S := by
  classical
  intro p
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (List ℕ)
  let R (n) := range (p.dir (Function.invFun e n))
  obtain ⟨a,ha,b⟩ := h R (fun _ => infinite_range_of_injective (p.inj _))
  refine ⟨a,ha,fun v => Chart.accepts (fun t => ?_)⟩
  have hi := (split_sides _ _).mp (b (e t)) v
  unfold R at hi
  rw [Function.leftInverse_invFun he t] at hi
  intro fin
  apply hi
  apply (fin.image (p.dir t)).subset
  rintro _ ⟨⟨i,rfl⟩,m⟩
  exact ⟨i,m,rfl⟩

/-- Small families of local bounds can be combined on all long addresses. -/
theorem bound_on_words {ι : Set (Set ℕ)} (h : #ι < boundingNumber) (F : ι → List ℕ → ℕ) :
    ∃ g : List ℕ → ℕ, ∀ i, ∃ N, ∀ s : List ℕ, N ≤ s.length → F i s ≤ g s := by
  classical
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat (List ℕ)
  let e (s : List ℕ) := Nat.pair s.length (k s)
  have he : Function.Injective e := fun _ _ l => hk (Nat.pair_eq_pair.mp l).2
  obtain ⟨g,hg⟩ := bounding_of_card_lt h (fun i n => F i (Function.invFun e n))
  refine ⟨g ∘ e,fun i => ?_⟩
  obtain ⟨N,H⟩ := hg i
  refine ⟨N, fun s l => ?_⟩
  have t := H (e s) (l.trans (Nat.left_le_pair _ _))
  simpa only [Function.leftInverse_invFun he s, Function.comp_apply] using t

theorem tree_of_small (h : R0.Splitting S) (sm : #S < boundingNumber) :
    TreeSplitting S := by
  classical
  intro p
  by_contra! fail
  have ex (a : S) : ∃ v, p.Small (· ∈ side a.val v) := by
    obtain ⟨v,hv⟩ := fail a.val a.property
    exact ⟨v,Chart.not_can_iff.mp hv⟩
  choose v hv using ex
  choose F b using fun a => Chart.small_iff_values.mp (hv a)
  obtain ⟨g,hg⟩ := bound_on_words sm F
  obtain ⟨x,hx⟩ := p.escape (fun s => max s.length (g s))
  have hi : (range (p.labels x)).Infinite := by
    intro fin
    obtain ⟨m,hm⟩ := fin.bddAbove
    have lt := (le_max_left _ _).trans_lt (hx m)
    rw [path_length] at lt
    exact lt.not_ge (hm (mem_range_self _))
  obtain ⟨a,ha,h'⟩ := h _ hi
  let z : S := ⟨a,ha⟩
  obtain ⟨n,hn⟩ := hg z
  obtain ⟨m,hm⟩ := b z x
  apply (split_sides _ _).mp h' (v z)
  apply ((finite_lt_nat (max n m)).image (p.labels x)).subset
  rintro _ ⟨⟨j,rfl⟩,hj⟩
  refine ⟨j,?_,rfl⟩
  by_contra! bad
  have l := le_of_not_gt (show ¬ j < max n m from bad)
  have g := (hm j ((le_max_right _ _).trans l) hj).trans
    (hn (path x j) (by rw [path_length]; exact (le_max_left _ _).trans l))
  exact ((le_max_right _ _).trans_lt (hx j)).not_ge g

theorem joint_tree_splitters : ∃ X : SIndex → Set ℕ,
    PositiveSplitters (range X) ∧ TreeSplitting (range X) := by
  classical
  have ex : ∃ S, (PositiveSplitters S ∧ TreeSplitting S) ∧ #S = R0.splittingNumber := by
    rcases lt_or_ge R0.splittingNumber boundingNumber with h|h
    · obtain ⟨S,hs,he⟩ := R0.exists_minimal_splitting
      exact ⟨S,⟨positive_of_small hs (he.trans_lt h),tree_of_small hs (he.trans_lt h)⟩,he⟩
    obtain ⟨S,hs,he⟩ := exists_minimum_omegaSplitting
    exact ⟨S,⟨positive_of_omega hs,tree_of_omega hs⟩,he.trans (le_antisymm
      (omegaSplitting_le_max.trans (max_le h le_rfl)) splittingNumber_le_omegaSplittingNumber)⟩
  obtain ⟨S,hs,he⟩ := ex
  have eq : #SIndex = #S := (mk_ord_toType _).trans he.symm
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  refine ⟨fun i => (e i).val,?_⟩
  rwa [show range (fun i => (e i).val) = S by
    ext a
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,fun ha => by
      obtain ⟨i,h⟩ := e.surjective ⟨a,ha⟩
      exact ⟨i,congrArg Subtype.val h⟩⟩]

theorem tree_splitting_minimum :
    IsLeast {κ : Cardinal.{0} | ∃ S, TreeSplitting S ∧ #S = κ} R0.splittingNumber := by
  obtain ⟨X,_,hx⟩ := joint_tree_splitters
  refine ⟨⟨_,hx,le_antisymm (mk_range_le.trans (mk_ord_toType _).le)
    (R0.splittingNumber_le hx.splitting)⟩,?_⟩
  rintro _ ⟨S,h,rfl⟩
  exact R0.splittingNumber_le h.splitting

end InfinitaryCombinatorics.MADTheory.PlusRamsey
