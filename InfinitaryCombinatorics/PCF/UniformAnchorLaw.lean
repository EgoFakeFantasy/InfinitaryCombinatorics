import InfinitaryCombinatorics.PCF.FloorPanelStack

/-!
# Uniform test recovery for every admissible law at almost every site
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
/-- Sitewise recovery: first discard a single U-small set of sites, then
test all inner laws at those sites. The discarded set may depend on the
query and depth. -/
theorem StablePanelLaw.uniform_anchor (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B)
    {p : ℕ × Cardinal.{u}} (he : U.Eventually (PureQuery μ B p)) :
    ∃ a, ∀ l ≥ a, U.Eventually fun j =>
      ∀ W, CutLaw (Y₀ l) i W → RowAnchor μ B j W → W.Eventually (PureQuery μ B p) := by
  classical
  have hu := (h.cut 0).ultra
  obtain ⟨a,ha⟩ := h.recovery hk hp hB hs.anti he
  refine ⟨a,?_⟩
  intro l hl
  let A (j : Point δ) (W : Ideal (Point δ)) :=
    CutLaw (Y₀ l) i W ∧ RowAnchor μ B j W ∧ ¬ W.Eventually (PureQuery μ B p)
  by_contra hen
  have hx : U.Eventually fun j => ∃ W, A j W := by
    apply U.eventually_mono ((hu.eventually_or_eventually_not _).resolve_left hen)
    intro j hj
    push Not at hj
    exact hj
  have aux (j : Point δ) : ∃ W, CutLaw (Y₀ l) i W ∧ ((∃ W, A j W) → A j W) := by
    by_cases hj : ∃ W, A j W
    · obtain ⟨W,hW⟩ := hj
      exact ⟨W,hW.1,fun _ => hW⟩
    exact ⟨U,h.cut l,fun hz => (hj hz).elim⟩
  choose V hV hA using aux
  choose b _ hb using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (hV j).ultra
  have hv : TerminalPanel k μ B (Y₀ l) i U V b :=
    ⟨hV,hb,U.eventually_mono hx (fun j hj =>
      ⟨Y₀ l,Subset.rfl,d,hs.plateau l,hV j,(hA j hj).2.1⟩)⟩
  have top := (hdm _ _ _ ((h.cut l).enlarge (hs.sub l)) h.defect).2.1
  have ht := hv.flatten hk hp hw hB hu h.defect ((hs.sub l).trans hRE) top
  have hh := ha l hl _ (hv.join hu) ⟨h.defect.below,h.defect.missing,ht⟩ (hv.test_inclusion hu)
  have hh' := (Ideal.fubini_eventually_iff U V _).mp hh
  exact hu.1.not_eventually_of_forall_not
    (fun j hj => (hA j hj.1).2.2 hj.2) (U.eventually_and hx hh')

end InfinitaryCombinatorics.PCF
