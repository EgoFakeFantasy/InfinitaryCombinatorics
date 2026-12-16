import InfinitaryCombinatorics.PCF.StationaryGapLaws
import InfinitaryCombinatorics.PCF.FirstScreenExit
import InfinitaryCombinatorics.PCF.FiniteLowScreen

/-!
# A finite generator test covering every row at the cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
theorem CutRowData.cut_test (h : CutRowData k μ G C) (i : Point δ) :
    ∃ P : Finset Cardinal.{u}, (∀ γ ∈ P, γ ≤ horizontalRow k 0 i) ∧
      ∀ n, ∃ γ ∈ P, G (horizontalRow k n i) ⊆ G γ := by
  classical
  obtain ⟨m,hm⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (h.system.generates _)
  let f := fun n => horizontalRow k (n+1) i
  let P := insert (horizontalRow k 0 i) ((Finset.range m).image f)
  have hx : horizontalRow k 0 i ∈ P := Finset.mem_insert_self _ _
  refine ⟨P,?_,?_⟩
  · intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl|hγ'
    · exact le_rfl
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hγ'
    exact ((finStep_lt_omegaStep (k i) (n+1)).trans (Order.lt_succ _)).le
  rintro (_|n)
  · exact ⟨_,hx,Subset.rfl⟩
  rcases lt_or_ge n m with hn|hn
  · exact ⟨f n,Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨n,Finset.mem_range.mpr hn,rfl⟩),Subset.rfl⟩
  exact ⟨_,hx,h.system.transitive _ _ (hm n hn)⟩

theorem CutRowData.middle_row (h : CutRowData k μ G C)
    (hr : ν.IsRegular) (hl : k j < ν) (hu : ν ≤ horizontalRow k 0 j) :
    ∃ n, ν = horizontalRow k n j := by
  rcases hu.eq_or_lt with he|he
  · exact ⟨0,he⟩
  have hm : ν < omegaStep (k j) := lt_of_le_of_ne (Order.lt_succ_iff.mp he) fun h' =>
    (omegaStep_singular (h.aleph j)).not_isRegular (h' ▸ hr)
  obtain ⟨m,hb⟩ := below_omegaStep hm
  obtain ⟨s,hs⟩ := mem_finStep_interval hl hb.le
  exact ⟨s.val+1,hs⟩

end InfinitaryCombinatorics.PCF
