import InfinitaryCombinatorics.PCF.StationaryPanelWitness

/-!
# Retain a single stationary floor at every refinement
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
theorem PersistentFloor.plateau (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hRD : R ⊆ D) (hT : T ⊆ R) (ht : IsClub T) :
    TracePlateau k μ B (terminalFloor k B T d) d := by
  refine ⟨h.stationary hd hu hT ht,?_,?_,fun _ hx => hx.2⟩
  · exact fun x hx => hc.singular hg (hr.limits _ (hRD (hT hx.1))) hu (hk x)
  · exact fun n ρ hρ ho => hr.rows n ρ hρ
      (ho.mono fun _ hx => hr.sub (hRD (hT hx.1)))

theorem TracePlateau.anchor_step (h : TracePlateau k μ B C d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) :
    ∃ D, IsClub D ∧ ∀ i U, CutLaw (C ∩ D) i U →
      ∃ V b, TerminalPanel k μ B C i U V b := by
  classical
  obtain ⟨D,hD,hx⟩ := row_anchor_club hd hu hk hB h.stationary h.rows
  refine ⟨D,hD,?_⟩
  intro i U hu'
  have hi := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed
    (hu'.enlarge inter_subset_right).strict_limit
  have aux (j : Point δ) : ∃ W, CutLaw C i W ∧
      (j ∈ (C ∩ D) ∩ Iio i → RowAnchor μ B j W) := by
    by_cases hj : j ∈ (C ∩ D) ∩ Iio i
    · obtain ⟨W,hw,ha⟩ := hx i hi j hj.1 hj.2
      exact ⟨W,hw,fun _ => ha⟩
    exact ⟨U,hu'.enlarge inter_subset_left,fun hz => (hj hz).elim⟩
  choose V hv ha using aux
  choose b _ hb using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular (fun x => (hu.trans (hk x)).le) (t,0)) (hv j).ultra
  exact ⟨V,b,hv,hb,U.eventually_mono hu'.sites
    (fun j hj => ⟨C,Subset.rfl,d,h,hv j,ha j hj⟩)⟩

end InfinitaryCombinatorics.PCF
