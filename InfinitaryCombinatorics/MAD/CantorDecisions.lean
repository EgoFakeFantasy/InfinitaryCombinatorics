import InfinitaryCombinatorics.MAD.CantorFinBW
import InfinitaryCombinatorics.MAD.FSigmaDiagonal

/-!
# Positive convergence and simultaneous binary decisions

The global property only tests sequences on ω itself. The hereditary
version tests every positive localization. All errors below are finite.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Forcing Invariants

variable {I J : SetIdeal ℕ}

/-- Every sequence in Cantor space converges on some positive set. -/
def CantorFinBW (J : SetIdeal ℕ) : Prop :=
  ∀ c : ℕ → Sacks.Space, ∃ R, Positive J R ∧ ∃ x, CantorConvergesOn c R x

theorem CantorConvergesOn.mono {c : ℕ → Sacks.Space} {R S : Set ℕ} {x : Sacks.Space}
    (h : CantorConvergesOn c R x) (hs : S ⊆ R) : CantorConvergesOn c S x :=
  fun k => (h k).subset (fun _ e => ⟨hs e.1,e.2⟩)

theorem cantorConvergesOn_iff_bits {c : ℕ → Sacks.Space} {R : Set ℕ} {x : Sacks.Space} :
    CantorConvergesOn c R x ↔ ∀ i, {n ∈ R | c n i ≠ x i}.Finite := by
  constructor
  · intro h i
    exact (h (i+1)).subset fun n hn =>
      ⟨hn.1,fun e => hn.2 (PiNat.res_eq_res.mp e (Nat.lt_succ_self i))⟩
  intro h k
  apply ((finite_lt_nat k).biUnion (fun i _ => h i)).subset
  rintro n ⟨hn,hne⟩
  by_contra bad
  exact hne (PiNat.res_eq_res.mpr fun i hi => by
    by_contra he
    exact bad (mem_iUnion₂.mpr ⟨i,hi,hn,he⟩))

theorem hereditaryCantorFinBW_iff_localize :
    HereditaryCantorFinBW J ↔ ∀ Q : Set ℕ, Positive J Q → CantorFinBW (J.localize (· ∈ Q)) := by
  constructor
  · intro h Q hQ c
    obtain ⟨R,hr,hp,x,hx⟩ := h Q hQ c
    exact ⟨R,fun hs => hp (J.subset_small hs (fun _ e => ⟨e,hr e⟩)),x,hx⟩
  intro h Q hQ c
  obtain ⟨R,hp,x,hx⟩ := h Q hQ c
  exact ⟨R ∩ Q,inter_subset_right,hp,x,hx.mono inter_subset_left⟩

theorem HereditaryCantorFinBW.cantorFinBW (h : HereditaryCantorFinBW J) (hj : J.IsProper) :
    CantorFinBW J := by
  intro c
  obtain ⟨R,_,hp,x,hx⟩ := h univ hj c
  exact ⟨R,hp,x,hx⟩

/-- Katětov maps need not be finite-to-one: take the image of the good
indices, so the exceptional indices are pushed forward as well. -/
theorem CantorFinBW.of_katetov (h : CantorFinBW J) (hk : Katetov I J) : CantorFinBW I := by
  obtain ⟨f,hf⟩ := hk
  intro c
  obtain ⟨R,hp,x,hx⟩ := h (c ∘ f)
  refine ⟨f '' R,katetovMap_iff_image.mp hf R hp,x,fun k => ?_⟩
  apply ((hx k).image f).subset
  rintro _ ⟨⟨n,hn,rfl⟩,hne⟩
  exact ⟨n,⟨hn,hne⟩,rfl⟩

theorem HereditaryCantorFinBW.of_rudinKeisler (h : HereditaryCantorFinBW J)
    (hk : RudinKeisler I J) : HereditaryCantorFinBW I := by
  obtain ⟨f,rfl⟩ := hk
  rw [hereditaryCantorFinBW_iff_localize] at h ⊢
  intro Q hQ
  exact (h (f ⁻¹' Q) hQ).of_katetov ⟨f,fun _ e => e⟩

theorem cantorFinBW_iff_decisions :
    CantorFinBW J ↔ ∀ D : ℕ → Set ℕ, ∃ s : Set ℕ, Positive J s ∧
      ∀ i, (s \ D i).Finite ∨ (s ∩ D i).Finite := by
  classical
  constructor
  · intro h D
    let c : ℕ → Sacks.Space := fun n i => decide (n ∈ D i)
    obtain ⟨s,hp,x,hx⟩ := h c
    refine ⟨s,hp,fun i => ?_⟩
    have hi := cantorConvergesOn_iff_bits.mp hx i
    cases he : x i with
    | false => exact Or.inr (hi.subset fun n hn => ⟨hn.1,by simp [c,he,hn.2]⟩)
    | true => exact Or.inl (hi.subset fun n hn => ⟨hn.1,by simp [c,he,hn.2]⟩)
  intro h c
  obtain ⟨s,hp,hd⟩ := h (fun i => {n | c n i = true})
  have bit (i : ℕ) : ∃ b : Bool, {n ∈ s | c n i ≠ b}.Finite := by
    rcases hd i with ht|hf
    · exact ⟨true,ht⟩
    exact ⟨false,hf.subset (fun n hn => ⟨hn.1,Bool.eq_true_of_not_eq_false hn.2⟩)⟩
  choose x hx using bit
  exact ⟨s,hp,x,cantorConvergesOn_iff_bits.mpr hx⟩

theorem FSigma.cantorFinBW (h : FSigma J) (hj : J.IsProper) : CantorFinBW J := by
  refine cantorFinBW_iff_decisions.mpr fun D => ?_
  obtain ⟨s,hp,_,hd⟩ := h.decide_avoiding hj D (countable_empty (α := Set ℕ)) (by simp [SmallFamily])
  exact ⟨s,hp,hd⟩

/-- Adding countably many small sets to the list of binary decisions
forces the finite-intersection alternative on each of them. -/
theorem CantorFinBW.decide_avoiding (h : CantorFinBW J) (hj : Admissible J) (D : ℕ → Set ℕ)
    {A : Set (Set ℕ)} (ha : A.Countable) (hs : SmallFamily J A) :
    ∃ s : Set ℕ, Positive J s ∧ (∀ a ∈ A, (s ∩ a).Finite) ∧
      ∀ i, (s \ D i).Finite ∨ (s ∩ D i).Finite := by
  obtain ⟨e,he⟩ := ((countable_range D).union ha).exists_eq_range
    ⟨_,Or.inl (mem_range_self 0)⟩
  obtain ⟨s,hp,hd⟩ := cantorFinBW_iff_decisions.mp h e
  have dec (a) (hm : a ∈ range D ∪ A) : (s \ a).Finite ∨ (s ∩ a).Finite := by
    rw [he] at hm
    obtain ⟨i,rfl⟩ := hm
    exact hd i
  refine ⟨s,hp,fun a ha => (dec a (Or.inr ha)).resolve_left ?_,
    fun i => dec _ (Or.inl (mem_range_self i))⟩
  intro hf
  apply hp
  exact J.subset_small (J.union_small (hs a ha) (hj.finite_small hf))
    (fun i hi => (em (i ∈ a)).elim Or.inl (fun hn => Or.inr ⟨hi,hn⟩))

theorem CantorFinBW.weakPIdeal (h : CantorFinBW J) (hj : Admissible J) : WeakPIdeal J := by
  intro r hr
  let D := fun i => {n | r n = i}
  obtain ⟨s,hp,ho,_⟩ := h.decide_avoiding hj D (countable_range D)
    (by rintro _ ⟨i,rfl⟩; exact hr i)
  exact ⟨s,hp,fun i => ho _ (mem_range_self i)⟩

end InfinitaryCombinatorics.SetIdeal
