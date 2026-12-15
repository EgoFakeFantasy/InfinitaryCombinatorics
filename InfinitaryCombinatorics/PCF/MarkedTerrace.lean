import InfinitaryCombinatorics.PCF.OmissionNormality

/-!
# A stationary family of robust marked traces

A countable choice of levels is made on the markers, not on the
support of an ultrafilter. Thus a single level works for stationarily
many persistent markers *and* for every later test on all of each
marked trace.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def MarkedTrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (D : Set (Point δ))
    (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ) (d : ℕ) (l : Point δ) : Prop :=
  l ∈ P d ∩ D ∧ PcfProject.Stationary (OmissionSites k B D l) ∧
    (∀ j ∈ OmissionSites k B D l, ∀ n ≥ d, TailJumpSystem k (P (f n)) j (r (f n))) ∧
    ∀ A : Set (Point δ), IsClub A → ∃ i > l, ∃ U τ,
      CutLaw (OmissionSites k B D l ∩ A) i U ∧ TerminalDefect k μ U τ ∧ (l,0) ∉ B τ

theorem ReceiverData.marked (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hs : PcfProject.Stationary {l ∈ D | PersistentOmission k μ B D l}) :
    ∃ d, PcfProject.Stationary {l | MarkedTrace k μ B D P r f d l} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (l) : ∃ d, l ∈ D → l ∈ P d := by
    by_cases hl : l ∈ D
    · obtain ⟨d,hp⟩ := h.levels.cover l (h.sub hl)
      exact ⟨d,fun _ => hp⟩
    exact ⟨0,fun hh => (hl hh).elim⟩
  choose m hm using aux
  obtain ⟨d,W,hW,hst,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω m hs
  refine ⟨d,stationary_mono ?_ hst⟩
  intro l hl
  obtain ⟨hlD,hp⟩ := hW hl
  have hlp : l ∈ P d ∩ D := ⟨(show m l = d from he hl) ▸ hm l hlD,hlD⟩
  have h0 (j) := (hu.trans (hk j)).le
  have hp' (j) := (mk_ord_toType δ).trans_lt (hk j)
  exact ⟨hlp,hp.stationary h0 hp' h.system,
    fun _ hj => h.tests.omission h.levels.mono hlp hj,
    fun _ ha => hp.laws h0 hp' h.system ha⟩


end InfinitaryCombinatorics.PCF
