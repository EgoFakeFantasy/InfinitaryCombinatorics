import InfinitaryCombinatorics.Principles.Coherence

/-! List guessing, simultaneous coding and antichains modulo NS. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X] {S : Set X}

/-- Lists indexed by ordinals strictly below the guessing point. -/
def DiamondMinusOn (S : Set X) : Prop :=
  ∃ d : X → X → Set X, (∀ x i, d x i ⊆ Iio x) ∧
    ∀ A : Set X, Stationary {x | x ∈ S ∧ ∃ i < x, d x i = A ∩ Iio x}

variable [WellFoundedLT X] [NoMaxOrder X]

theorem DiamondOn.minus [Nonempty X] (hd : DiamondOn S) (hc : Order.cof X ≠ ℵ₀) :
    DiamondMinusOn S := by
  obtain ⟨d, hi, hg⟩ := hd
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨b,hb⟩ := exists_gt a
  exact ⟨fun x _ => d x, fun x _ => hi x, fun A =>
    ((hg A).inter_club (PcfProject.isClub_Ici b) hc).mono
      fun _ h => ⟨h.1.1, a, hb.trans_le h.2, h.1.2⟩⟩

/-- Kunen's diagonal argument. If every column fails, code all its
counterexamples at once and close the guessing point under the pairing. -/
theorem DiamondMinusOn.diamond [Infinite X] (hd : DiamondMinusOn S)
    (hc : Order.cof X ≠ ℵ₀) (hi : ∀ x : X, #(Iic x) < Order.cof X) : DiamondOn S := by
  classical
  obtain ⟨d,_,hg⟩ := hd
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(X × X) = #X from
    by rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk X)])
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => by simpa using hi x)
  choose up hup using fun i : X => exists_gt i
  let col (i x : X) := {y | y < x ∧ e (i,y) ∈ d x i}
  by_contra hn
  have bad (i : X) : ∃ A : Set X, ∃ C : Set X, IsClub C ∧
      ∀ x ∈ C, x ∈ S → col i x ≠ A ∩ Iio x := by
    by_contra! h
    refine hn ⟨col i, fun _ _ hy => hy.1, fun A C hC => ?_⟩
    obtain ⟨x,hx,hs,he⟩ := h A C hC
    exact ⟨x,⟨hs,he⟩,hx⟩
  choose A C hC ha using bad
  let B := e '' {p : X × X | p.2 ∈ A p.1}
  have hclose := diag (fun i => PcfProject.DiagonalInter (fun y => Ici (up (e (i,y)))))
    (fun i => diag _ (fun y => PcfProject.isClub_Ici _))
  obtain ⟨x,⟨hx,i,hi',he⟩,hxc,hcl⟩ := hg B _ ((diag C hC).inter hc hclose)
  apply ha i x (hxc i hi') hx
  ext y
  have hpair : e (i,y) ∈ B ↔ y ∈ A i := e.injective.mem_set_image
  change (y < x ∧ e (i,y) ∈ d x i) ↔ y ∈ A i ∧ y < x
  by_cases hy : y < x
  · have hp := (hup (e (i,y))).trans_le (hcl i hi' y hy)
    simp only [he,mem_inter_iff,mem_Iio,hpair,hp,hy,true_and,and_true]
  · simp [hy]

omit [WellFoundedLT X] in
/-- A full power-set-sized antichain of stationary sets modulo NS.
In fact pairwise intersections are bounded. -/
theorem DiamondOn.stationary_antichain (hd : DiamondOn S) :
    ∃ F : Set X → Set X, Function.Injective F ∧ (∀ A, F A ⊆ S ∧ Stationary (F A)) ∧
      ∀ A B, A ≠ B → ∃ y, F A ∩ F B ⊆ Iic y := by
  obtain ⟨d, _, hg⟩ := hd
  let F := fun A : Set X => {x | x ∈ S ∧ d x = A ∩ Iio x}
  have hb (A B : Set X) (h : A ≠ B) : ∃ y, F A ∩ F B ⊆ Iic y := by
    obtain ⟨y,hy⟩ := guess_overlap_bounded h d
    exact ⟨y, fun x hx => hy x hx.1.2 hx.2.2⟩
  refine ⟨F, ?_, fun A => ⟨fun _ hx => hx.1, hg A⟩, hb⟩
  intro A B he
  by_contra hn
  obtain ⟨y,hy⟩ := hb A B hn
  obtain ⟨z,hz⟩ := exists_gt y
  obtain ⟨x,hx,hzx⟩ := hg A _ (PcfProject.isClub_Ici z)
  exact (hz.trans_le hzx).not_ge (hy ⟨hx, he ▸ (show x ∈ F A from hx)⟩)

/-- A local family of at most |α| candidates suffices. This version
does not require a prior enumeration of a hierarchy level. -/
theorem diamond_of_small_lists [Infinite X] (hc : Order.cof X ≠ ℵ₀)
    (hi : ∀ x : X, #(Iic x) < Order.cof X)
    (L : X → Set (Set X)) (hsize : ∀ x, #(L x) ≤ #(Iio x))
    (hguess : ∀ A : Set X, Stationary {x | x ∈ S ∧ A ∩ Iio x ∈ L x}) :
    DiamondOn S := by
  classical
  refine DiamondMinusOn.diamond ?_ hc hi
  let e : ∀ x, L x ↪ Iio x := fun x => Classical.choice (hsize x)
  let d (x i : X) := {y | y < x ∧ ∃ a : L x, (e x a).val = i ∧ y ∈ a.val}
  refine ⟨d, fun _ _ _ h => h.1, fun A => (hguess A).mono ?_⟩
  intro x hx
  let a : L x := ⟨A ∩ Iio x,hx.2⟩
  refine ⟨hx.1, _, (e x a).property, ?_⟩
  ext y
  constructor
  · rintro ⟨_,b,hb,hy⟩
    have he : b = a := (e x).injective (Subtype.ext hb)
    exact (he ▸ hy : y ∈ a.val)
  · exact fun h => ⟨h.2, a, rfl, h⟩

end InfinitaryCombinatorics
