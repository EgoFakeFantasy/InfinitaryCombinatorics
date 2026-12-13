import InfinitaryCombinatorics.Invariants.IdealSystems
import InfinitaryCombinatorics.Invariants.Localization
import InfinitaryCombinatorics.MAD.VanDouwen

/-! Parameterized localization and anti-localization.
An anti-localization challenge is a slalom. Its real response must
eventually avoid the slalom. A zero width is allowed. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal Relational
universe u
namespace Localization

abbrev Slalom (b : ℕ → Type u) (h : ℕ → ℕ) :=
  {s : ∀ n, Finset (b n) // ∀ n, (s n).card ≤ h n}

variable {b : ℕ → Type u} {h k : ℕ → ℕ}

def Catches (x : ∀ n, b n) (s : Slalom b h) := ∃ N, ∀ n ≥ N, x n ∈ s.val n
def Hits (x : ∀ n, b n) (s : Slalom b h) := {n | x n ∈ s.val n}.Infinite
def Avoid (s : Slalom b h) (x : ∀ n, b n) := ¬ Hits x s

theorem avoid_iff {s : Slalom b h} {x : ∀ n, b n} :
    Avoid s x ↔ ∃ N, ∀ n ≥ N, x n ∉ s.val n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (not_infinite.mp h).bddAbove
    exact ⟨n+1,fun i hi hm => (Nat.not_succ_le_self _) (hi.trans (hn hm))⟩
  · rintro ⟨n,hn⟩ he
    exact he ((finite_lt_nat n).subset fun i hi => lt_of_not_ge fun h => hn i h hi)

theorem hits_le_catches (b : ℕ → Type u) (h : ℕ → ℕ) :
    GT (Hits (b := b) (h := h)) (Catches (b := b) (h := h)) := by
  refine ⟨id,id,?_⟩
  rintro x s ⟨n,hn⟩ hf
  obtain ⟨m,hm⟩ := hf.bddAbove
  exact (Nat.lt_succ_self m).not_ge ((le_max_right n (m+1)).trans (hm (hn _ (le_max_left _ _))))

theorem width_le (b : ℕ → Type u) (hw : h ≤ k) :
    GT (Catches (b := b) (h := k)) (Catches (b := b) (h := h)) ∧
    GT (Avoid (b := b) (h := h)) (Avoid (b := b) (h := k)) := by
  let widen (s : Slalom b h) : Slalom b k := ⟨s.val,fun i => (s.property i).trans (hw i)⟩
  exact ⟨⟨id,widen,fun _ _ h => h⟩,⟨widen,id,fun _ _ h => h⟩⟩

theorem anti_duality (b : ℕ → Type u) (h : ℕ → ℕ) :
    bounding (Avoid (b := b) (h := h)) = dominating (Hits (b := b) (h := h)) ∧
    dominating (Avoid (b := b) (h := h)) = bounding (Hits (b := b) (h := h)) :=
  ⟨bounding_dual _,dominating_dual _⟩

theorem escapes (hw : ∀ n, (h n : Cardinal.{u}) < #(b n)) (s : Slalom b h) :
    ∃ x, Avoid s x := by
  have ex (n) : ∃ y, y ∉ s.val n := by
    by_contra! he
    have eq : (↑(s.val n) : Set (b n)) = Set.univ := eq_univ_of_forall he
    apply (hw n).not_ge
    rw [← mk_univ (α := b n),← eq,Finset.coe_sort_coe,mk_coe_finset]
    exact_mod_cast s.property n
  choose x hx using ex
  exact ⟨x,avoid_iff.mpr ⟨0,fun n _ => hx n⟩⟩

theorem localizes (hw : ∀ n, 0 < h n) (x : ∀ n, b n) :
    ∃ s : Slalom b h, Catches x s :=
  ⟨⟨fun i => {x i},fun i => by rw [Finset.card_singleton]; exact hw i⟩,0,fun i _ => Finset.mem_singleton_self _⟩

abbrev NatSlalom (h : ℕ → ℕ) := Slalom (fun _ => ℕ) h

theorem ed_equivalence : Equivalent MADTheory.ED
    (Avoid (b := fun _ => ℕ) (h := fun _ => 1)) := by
  classical
  constructor
  · refine ⟨fun f => ⟨fun n => {f n},by simp⟩,id,fun f g h => ?_⟩
    exact (not_infinite.mp h).subset fun i hi => Finset.mem_singleton.mpr (Eq.symm hi)
  · have ex (s : NatSlalom (fun _ => 1)) (n : ℕ) : ∃ y, ∀ z ∈ s.val n, y = z := by
      by_cases h : (s.val n).Nonempty
      · obtain ⟨y,hy⟩ := h
        exact ⟨y,fun _ hz => Finset.card_le_one.mp (s.property n) _ hy _ hz⟩
      · exact ⟨0,fun _ hz => (h ⟨_,hz⟩).elim⟩
    choose f hf using ex
    exact ⟨f,id,fun s g he h => h (he.subset fun i hi => hf s i _ hi)⟩

theorem eventual_le_localization (h : ℕ → ℕ) :
    GT EventuallyLE (Catches (b := fun _ => ℕ) (h := h)) := by
  refine ⟨id,fun s n => (s.val n).sup id,?_⟩
  rintro f s ⟨n,hn⟩
  exact ⟨n,fun i hi => Finset.le_sup (f := id) (hn i hi)⟩

open SetIdeal Cichon in
theorem localization_le_null :
    ∃ h, GT (Catches (b := fun _ => ℕ) (h := h)) (inclusion nullIdeal) := by
  obtain ⟨h,hh⟩ := null_localization
  choose s hs hcatch using fun a : Members nullIdeal => hh _ a.property
  exact ⟨h,fun f => ⟨_,strikes_small f⟩,fun a => ⟨s a,hs a⟩,fun f a he => hcatch a f he⟩

end Localization

open MADTheory
def MaximalED (F : Set (ℕ → ℕ)) := F.Pairwise ED ∧ ∀ f, ∃ g ∈ F, ¬ ED f g
noncomputable def edNumber := minimumSize MaximalED

theorem maximalED_of_vanDouwen {F} (h : VanDouwen F) : MaximalED F := by
  refine ⟨h.1,fun f => ?_⟩
  obtain ⟨g,hg,he⟩ := h.2 _ infinite_univ f
  exact ⟨g,hg,fun h => he (h.subset fun _ hi => hi.2)⟩

theorem ed_bounds : boundingNumber ≤ edNumber ∧ edNumber ≤ 𝔠 := by
  obtain ⟨D,hD,e⟩ := exists_vanDouwen
  have h := maximalED_of_vanDouwen hD
  obtain ⟨F,hF,he⟩ := minimumSize_attained ⟨_,h⟩
  refine ⟨?_,(minimumSize_le h).trans_eq e⟩
  have hu : Relational.Unbounded EventuallyLE F := by
    rintro ⟨g,hg⟩
    obtain ⟨f,hf,hn⟩ := hF.2 (fun n => g n+1)
    obtain ⟨N,hN⟩ := hg f hf
    apply hn
    apply (finite_lt_nat N).subset
    intro i hi
    change g i + 1 = f i at hi
    exact lt_of_not_ge fun e => (Nat.not_succ_le_self _) (hi.trans_le (hN _ e))
  exact (minimumSize_le hu).trans_eq he

end InfinitaryCombinatorics.Invariants
