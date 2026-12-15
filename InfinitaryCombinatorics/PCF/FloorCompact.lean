import InfinitaryCombinatorics.PCF.TerminalFloor

/-!
# Compress one whole terminal tail space to finitely many of its own labels

All witnesses must concentrate on the stated trace and contain
every strict tail below i. A finite cover from arbitrary earlier
support is insufficient.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def TerminalTest (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (s t : Point δ) : Prop :=
  (t,0) ∈ B (horizontalRow k 0 s)

structure FloorCover (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (C : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (Y : Set (Point δ)) : Prop where
  finite : Y.Finite
  label : ∀ s ∈ Y, horizontalRow k 0 s < τ ∧ AtTail (horizontalRow k 0) C i (horizontalRow k 0 s)
  covers : ∀ W, CutLaw C i W → ∃ s ∈ Y, W.Eventually (TerminalTest k B s)

theorem compact_terminal_cover (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hi : ∃ j, j < i)
    (hr : ∀ ν, AtTail (horizontalRow k 0) C i ν → ν < τ ∧ ν ∈ range (horizontalRow k 0)) :
    ∃ Y, FloorCover k B C i τ Y := by
  classical
  let J := cutWindow (C ∩ Iio i) i hi
  let K := {s : Point δ // horizontalRow k 0 s < τ ∧
    AtTail (horizontalRow k 0) C i (horizontalRow k 0 s)}
  let Q (s : K) := TerminalTest k B s.val
  have hex : ∃ A : Finset K, J.Eventually (finitePredicateUnion Q A) := by
    by_contra hn
    have hA (A : Finset K) : (J.extendBy (finitePredicateUnion Q A)).IsProper := by
      rw [Ideal.extendBy_isProper_iff_not_eventually]
      exact fun h => hn ⟨A,h⟩
    obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J Q hA
    have hl := (cutWindow.law hw hle (C := C) Subset.rfl).1
    obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun x => rowArray_regular hk (x,0)) hw
    obtain ⟨hlt,s,rfl⟩ := hr ν ⟨W,hl,hν⟩
    exact (hw.small_iff_not_eventually _).mp (hsm ⟨s,hlt,W,hl,hν⟩)
      (terminal_generator_large hk hp hB hw hν)
  obtain ⟨A,t,hti,hcover⟩ := hex
  refine ⟨Subtype.val '' (A : Set K),A.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨s,_,rfl⟩
    exact s.property
  intro W hW
  have hcov : W.Eventually (finitePredicateUnion Q A) :=
    W.eventually_mono (W.eventually_and hW.sites (hW.finalSeg t hti))
      fun _ h => not_not.mp (hcover _ h.1 h.2)
  obtain ⟨s,hs,hs'⟩ := hW.ultra.exists_eventually_of_finset_cover (P := Q) A hcov
  exact ⟨s.val,⟨s,hs,rfl⟩,hs'⟩

end InfinitaryCombinatorics.PCF
