import Formalizations.MeetingMAD.Core
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

namespace Formalizations.MeetingMAD

open Set

/-- Every r-subset of the finite vertex pool is an edge. -/
def Clique (r : ℕ) (H : Set (Finset ℕ)) (V : Finset ℕ) : Prop :=
  ∀ e : Finset ℕ, e ⊆ V → e.card = r → e ∈ H

/-- Largest clique cardinality in a finite ambient pool. Vacuous cliques
of size below the arity are permitted. -/
noncomputable def cliqueRank (r : ℕ) (V : Finset ℕ) (H : Set (Finset ℕ)) : ℕ := by
  classical
  exact (V.powerset.filter (Clique r H)).sup Finset.card

theorem Clique.mono {r : ℕ} {H G : Set (Finset ℕ)} {V : Finset ℕ}
    (h : Clique r H V) (hHG : H ⊆ G) : Clique r G V :=
  fun e he hc => hHG (h e he hc)

theorem Clique.restrict {r : ℕ} {H : Set (Finset ℕ)} {V U : Finset ℕ}
    (h : Clique r H V) (hUV : U ⊆ V) : Clique r H U :=
  fun e he hc => h e (he.trans hUV) hc

theorem card_le_cliqueRank {r : ℕ} {V U : Finset ℕ} {H : Set (Finset ℕ)}
    (hUV : U ⊆ V) (h : Clique r H U) :
    U.card ≤ cliqueRank r V H := by
  classical
  unfold cliqueRank
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUV,h⟩)

theorem cliqueRank_le_iff {r K : ℕ} {V : Finset ℕ} {H : Set (Finset ℕ)} :
    cliqueRank r V H ≤ K ↔ ∀ U ⊆ V, Clique r H U → U.card ≤ K := by
  classical
  constructor
  · intro h U hUV hU
    exact le_trans (card_le_cliqueRank hUV hU) h
  · intro h
    unfold cliqueRank
    apply Finset.sup_le_iff.mpr
    intro U hU
    obtain ⟨hUV,hcl⟩ := Finset.mem_filter.mp hU
    exact h U (Finset.mem_powerset.mp hUV) hcl

theorem cliqueRank_mono {r : ℕ} {V U : Finset ℕ} (hVU : V ⊆ U)
    {H G : Set (Finset ℕ)} (hHG : H ⊆ G) :
    cliqueRank r V H ≤ cliqueRank r U G :=
  cliqueRank_le_iff.mpr (fun X hXV hX =>
    card_le_cliqueRank (hXV.trans hVU) (hX.mono hHG))

def edgeDomain (r : ℕ) (V : Finset ℕ) : Set (Finset ℕ) :=
  {e | e ⊆ V ∧ e.card = r}

theorem edgeDomain_mono {r : ℕ} {V U : Finset ℕ} (h : V ⊆ U) :
    edgeDomain r V ⊆ edgeDomain r U :=
  fun _ he => ⟨he.1.trans h,he.2⟩

theorem cliqueRank_full (r : ℕ) (V : Finset ℕ) :
    cliqueRank r V (edgeDomain r V) = V.card := by
  apply le_antisymm
  · exact cliqueRank_le_iff.mpr (fun U hUV _ => Finset.card_le_card hUV)
  · exact card_le_cliqueRank (Finset.Subset.refl _) (fun e he hc => ⟨he,hc⟩)

/-- Domain restriction decreases every derivative, not just the initial graph. -/
theorem clique_derivative_restrict {r : ℕ} {V U : Finset ℕ} (hVU : V ⊆ U)
    {H G : Set (Finset ℕ)} (hHG : H ⊆ G) (c : ℕ → ℕ) (j : ℕ) :
    derivative (edgeDomain r V) (cliqueRank r V) c j H ⊆
      derivative (edgeDomain r U) (cliqueRank r U) c j G :=
  derivative_domain_mono (edgeDomain_mono hVU)
    (fun _ _ h => cliqueRank_mono hVU h) j hHG

def link (x : ℕ) (H : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {e | insert x e ∈ H}

def forwardPool (V : Finset ℕ) (x : ℕ) : Finset ℕ :=
  V.filter (x < ·)

theorem forwardPool_subset (V : Finset ℕ) (x : ℕ) : forwardPool V x ⊆ V :=
  Finset.filter_subset _ _

theorem not_mem_forwardPool (V : Finset ℕ) (x : ℕ) : x ∉ forwardPool V x := by
  simp [forwardPool]

/-- The exact augmentation used to lower the outer cap. -/
theorem Clique.augment {r x : ℕ} {V : Finset ℕ} {H : Set (Finset ℕ)}
    (hx : x ∉ V) (h : Clique (r+1) H V) (hl : Clique r (link x H) V) :
    Clique (r+1) H (insert x V) := by
  classical
  intro e he hc
  by_cases hxe : x ∈ e
  · have hes : e.erase x ⊆ V := by
      intro y hy
      have hy' := he (Finset.mem_of_mem_erase hy)
      rcases Finset.mem_insert.mp hy' with hxy | hV
      · exact (Finset.ne_of_mem_erase hy hxy).elim
      · exact hV
    have hcard : (e.erase x).card = r := by
      have := Finset.card_erase_add_one hxe
      omega
    have hed := hl _ hes hcard
    change insert x (e.erase x) ∈ H at hed
    rwa [Finset.insert_erase hxe] at hed
  · apply h e (fun y hy => ?_) hc
    rcases Finset.mem_insert.mp (he hy) with rfl | hy'
    · exact (hxe hy).elim
    · exact hy'

end Formalizations.MeetingMAD