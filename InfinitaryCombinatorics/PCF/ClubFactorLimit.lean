import InfinitaryCombinatorics.PCF.PrescribedPpCuts
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-!
# Factor limits on a club

Suppose a fixed club has a point below each term of a strictly increasing
sequence of cardinals and above all earlier terms. Every strict factor limit
of a subfamily below the ambient cardinal then lies on this club.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u

/-- A family smaller than the cofinality of L cannot accumulate at L
or above it when all its factors lie below L. -/
theorem FactorLimit.lt_of_lt_cof {I : Type u} {a : I → Cardinal.{u}} {μ L : Cardinal.{u}}
    (hl : FactorLimit a μ) (size : #I < L.ord.cof) (below : ∀ i, a i < L) :
    μ < L := by
  rcases lt_trichotomy μ L with lt | rfl | gt
  · exact lt
  · exact (size.not_ge hl.cof_le).elim
  obtain ⟨i,hi,_⟩ := hl.2 L gt
  exact (hi.not_ge (below i).le).elim

variable {δ L μ : Cardinal.{u}} {r : Point δ → Cardinal.{u}}

theorem factorLimit_lt_of_countable {T : Set (Point δ)}
    (hl : FactorLimit (fun i : T => r i.val) μ) (size : #T ≤ ℵ₀)
    (cof : L.ord.cof = ℵ₁) (below : ∀ i, r i < L) : μ < L :=
  hl.lt_of_lt_cof (size.trans_lt (aleph0_lt_aleph_one.trans_eq cof.symm))
    (fun i => below i.val)

/-- Above any ordinal below μ, choose two increasing approximations to μ.
The club point before the second lies strictly between them, so the
initial ordinal of μ is a strict limit point of D. -/
theorem factorLimit_mem_club {m : Point δ → Point L} {D : Set (Point L)}
    (hd : IsClub D) (hg : StrictMono r)
    (sep : ∀ i, m i ∈ D ∧ (Ordinal.ToType.mk.symm (m i)).val < (r i).ord ∧
      ∀ j < i, (r j).ord < (Ordinal.ToType.mk.symm (m i)).val)
    {T : Set (Point δ)} (hl : FactorLimit (fun i : T => r i.val) μ) (hb : μ < L) :
    ∃ x ∈ D, (Ordinal.ToType.mk.symm x).val = μ.ord := by
  let x : Point L := Ordinal.ToType.mk ⟨μ.ord,ord_lt_ord.mpr hb⟩
  have val : (Ordinal.ToType.mk.symm x).val = μ.ord := by simp [x]
  have below (i : T) (hi : r i.val < μ) : m i.val < x := by
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
    change (Ordinal.ToType.mk.symm (m i.val)).val < (Ordinal.ToType.mk.symm x).val
    rw [val]
    exact (sep i.val).2.1.trans (ord_lt_ord.mpr hi)
  refine ⟨x,?_,val⟩
  apply PcfProject.strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed
  obtain ⟨i,_,hi⟩ := hl.2 0 hl.1
  refine ⟨⟨m i.val,below i hi⟩,fun y hy => ?_⟩
  have low : (Ordinal.ToType.mk.symm y).val < μ.ord := by
    rw [← val]
    exact Ordinal.ToType.mk.symm.strictMono hy
  obtain ⟨j,hj,hjμ⟩ := hl.2 _ (lt_ord.mp low)
  obtain ⟨k,hjk,hkμ⟩ := hl.2 _ hjμ
  have lt : j.val < k.val := hg.lt_iff_lt.mp hjk
  refine ⟨m k.val,(sep k.val).1,?_,below k hkμ⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
  exact (lt_ord.mpr hj).trans ((sep k.val).2.2 j.val lt)

end InfinitaryCombinatorics.PCF
