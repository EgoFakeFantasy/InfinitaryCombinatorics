import Formalizations.MeetingMADArithmetic.Selection

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators
open Formalizations.MeetingMAD

/-- Tail rank bounds on finite rows give a true global cube bound in a
separated array. The finitely many initial rows are paid explicitly. -/
theorem global_cubeSmall_of_small {D A : ℕ → Finset ℤ}
    (hD : Separated D) (hA : ∀ n, A n ⊆ D n)
    (hsmall : Small (fun n => cubeRank (D n)) (fun n => (↑(A n) : Set ℤ))) :
    CubeSmall (global A) := by
  classical
  obtain ⟨K,N,hN⟩ := hsmall
  apply global_cubeSmall_of_uniform hD hA
  refine ⟨max K ((Finset.range N).sup (fun n => (D n).card)),fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (cubeRank_le_card _ _).trans ((Finset.le_sup (f := fun n => (D n).card)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))

/-- Actual nonreduction. The argument uses only a countably chain-closed
dissociated cone and the genuine square cone receiver. No CH, generic real,
or universal claim about all internally directed families is used. -/
theorem no_cube_reduction (f : SquarePoint → ℕ) : ¬CubeReduction f := by
  classical
  intro hf
  obtain ⟨E,idx,hidx,hrow,hsep,hR⟩ := select_separated hf
  let D := selectionTarget f E
  let R := selectionRaw E
  let Φ : State D → Set SquarePoint := fun A =>
    {p ∈ R | (f p : ℤ) ∈ global A.val}
  have hsmall (A : State D) : squareIdeal.Small (fun p => p ∈ Φ A) :=
    squareIdeal.subset_small (hf _ (A.global_small hsep)) (fun _ hp => hp.2)
  have hmono : ∀ (A B : State D), A ≤ B → (Φ A \ Φ B).Finite := by
    intro A B hab
    obtain ⟨N,hN⟩ := hab
    let F : Set SquarePoint := ⋃ i ∈ (↑(Finset.range N) : Set ℕ), (↑(E i) : Set SquarePoint)
    have hF : F.Finite := (Finset.range N).finite_toSet.biUnion
      (fun i _ => (E i).finite_toSet)
    apply hF.subset
    rintro p ⟨hp,hp'⟩
    obtain ⟨i,hi⟩ := hp.1
    obtain ⟨j,hj⟩ := hp.2
    have h1 : (f p : ℤ) ∈ D i := Finset.mem_image.mpr ⟨p,hi,rfl⟩
    have h2 : (f p : ℤ) ∈ D j := A.property.1 j hj
    have he : i = j := separated_disjoint hsep h1 h2
    subst j
    have hiN : i < N := by
      by_contra! hh
      apply hp'
      exact ⟨⟨i,hi⟩,i,hN i hh hj⟩
    exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hiN,hi⟩
  obtain ⟨q,hq,S,hSR,hS,hclear⟩ := actual_square_cone_escape R hR
    (state_chainUpper D) Φ hmono (State.empty D) (fun q _ => hsmall q)
  let T (n : ℕ) : Finset ℤ :=
    ((E n).filter (fun p => p ∈ S)).image (fun p => (f p : ℤ))
  have hT (n : ℕ) : T n ⊆ D n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,rfl⟩
  have hglob : global T = (fun p : SquarePoint => (f p : ℤ)) '' S := by
    ext x
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
      exact ⟨p,(Finset.mem_filter.mp hp).2,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨n,hn⟩ := hSR hp
      exact ⟨n,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hn,hp⟩,rfl⟩⟩
  have hpos : Positive (fun n => cubeRank (D n)) (fun n => (↑(T n) : Set ℤ)) := by
    apply (positive_iff_not_small _ _).2
    intro hs
    apply hS
    have hg := hf _ (global_cubeSmall_of_small hsep hT hs)
    apply squareIdeal.subset_small hg
    intro p hp
    rw [hglob]
    exact ⟨p,hp,rfl⟩
  obtain ⟨B,hqB,hhit⟩ := state_denseHit D q (fun n => (↑(T n) : Set ℤ))
    (fun n x hx => hT n hx) hpos
  have hfin := hclear B hqB
  have hrows := hfin.image (fun p : SquarePoint => p.val.1)
  obtain ⟨M,hM⟩ := hrows.bddAbove
  apply hhit
  refine ⟨M+1,fun n hn => Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hx
  obtain ⟨hpE,hpS⟩ := Finset.mem_filter.mp hp
  have hy' : x ∈ B.val n := hy
  have hpΦ : p ∈ Φ B := ⟨⟨n,hpE⟩,n,by simpa only [he] using hy'⟩
  have hrowBound : p.val.1 ≤ M := hM (Set.mem_image_of_mem _ ⟨hpS,hpΦ⟩)
  rw [hrow n p hpE] at hrowBound
  have hidx' : n ≤ idx n := hidx.id_le n
  omega

/-- Integral AP-small sets. AP length is d+1, so the finite-rank cutoff is
identical to the usual exclusion of arbitrarily long nonconstant APs. -/
def APSmall (A : Set ℤ) : Prop := ∃ K : ℕ, ∀ d, AP d A → d ≤ K

def FolkmanSmall (A : Set ℤ) : Prop := ∃ K : ℕ, ∀ d, Folkman d A → d ≤ K

theorem cubeSmall_apSmall {A : Set ℤ} : CubeSmall A → APSmall A := by
  rintro ⟨K,hK⟩
  exact ⟨K,fun d hd => hK d (ap_cube hd)⟩

theorem cubeSmall_folkmanSmall {A : Set ℤ} : CubeSmall A → FolkmanSmall A := by
  rintro ⟨K,hK⟩
  exact ⟨K,fun d hd => hK d (folkman_cube hd)⟩

def natCubeSmall (A : Set ℕ) : Prop :=
  CubeSmall ((fun n : ℕ => (n : ℤ)) '' A)

def natAPSmall (A : Set ℕ) : Prop :=
  APSmall ((fun n : ℕ => (n : ℤ)) '' A)

def natFolkmanSmall (A : Set ℕ) : Prop :=
  FolkmanSmall ((fun n : ℕ => (n : ℤ)) '' A)

/-- Exact Katětov-map obstruction phrased directly on subsets of the natural
numbers. The cardinal-free conclusion is a boundary of the square source,
NOT a nonexistence theorem for W-MAD. -/
theorem no_nat_cube_reduction (f : SquarePoint → ℕ) :
    ¬(∀ A : Set ℕ, natCubeSmall A →
      squareIdeal.Small (fun p => f p ∈ A)) := by
  intro h
  apply no_cube_reduction f
  intro S hS
  apply h {n | (n : ℤ) ∈ S}
  apply cubeSmall_mono _ hS
  rintro _ ⟨n,hn,rfl⟩
  exact hn

theorem no_nat_AP_reduction (f : SquarePoint → ℕ) :
    ¬(∀ A : Set ℕ, natAPSmall A →
      squareIdeal.Small (fun p => f p ∈ A)) := by
  intro h
  apply no_nat_cube_reduction f
  exact fun A hA => h A (cubeSmall_apSmall hA)

theorem no_nat_Folkman_reduction (f : SquarePoint → ℕ) :
    ¬(∀ A : Set ℕ, natFolkmanSmall A →
      squareIdeal.Small (fun p => f p ∈ A)) := by
  intro h
  apply no_nat_cube_reduction f
  exact fun A hA => h A (cubeSmall_folkmanSmall hA)

end Formalizations.MeetingMADArithmetic

