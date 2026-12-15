import InfinitaryCombinatorics.PCF.RigidPanelValue

/-!
# A countable descending stack of genuine panels with one fixed outer law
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
structure PanelStack (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (Y₀ : ℕ → Set (Point δ)) : Prop where
  anti : Antitone Y₀
  sub : ∀ l, Y₀ l ⊆ R
  step : ∀ l i U, CutLaw (Y₀ (l+1)) i U → ∃ V b, TerminalPanel k μ B (Y₀ l) i U V b

structure StablePanelLaw (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (U : Ideal (Point δ)) : Prop extends
    SaturatedPanelLaw k μ B Y₀ i τ U where
  panels : ∀ l, ∃ V b, ExactPanel k μ B (Y₀ l) i U τ V b
  fixed : ∀ n, ∃ d, ∀ l ≥ d, ∀ V b, ExactPanel k μ B (Y₀ l) i U τ V b →
    SameCappedValue k μ n U (U.fubini V)

theorem PanelStack.stable (h : PanelStack k μ B R Y₀)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hdm : DominantTrace k μ B E R)
    (hU : CutLaw (⋂ l, Y₀ l) i U) (ht : TerminalDefect k μ U τ) :
    ∃ W, StablePanelLaw k μ B Y₀ i τ W := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨W,hW⟩ := exists_saturated_panel_law h0 hp hB (Y₀ := Y₀)
    ⟨U,fun l => hU.enlarge (iInter_subset _ l),ht⟩
  refine ⟨W,hW,?_,hW.row_recovery h0 hp hB h.anti⟩
  intro l
  obtain ⟨V,b,hp'⟩ := h.step l i W (hW.cut (l+1))
  have hl : DominantTrace k μ B E (Y₀ l) :=
    fun _ _ _ hj hj' => hdm _ _ _ (hj.enlarge (h.sub l)) hj'
  exact ⟨V,b,hp'.exact_panel hu hk hc hg hw hB (hW.cut (l+1)) hW.defect
    (h.anti (Nat.le_succ l)) ((h.sub l).trans hr) hl⟩

theorem ReceiverData.panel_stack (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hR : IsClub R) (hsub : R ⊆ D) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let Z := {Y : Set (Point δ) // IsClub Y ∧ Y ⊆ R}
  have aux (s : Z) : ∃ t : Z, t.val ⊆ s.val ∧ TerraceReflection k μ B s.val t.val := by
    obtain ⟨Y,hy,hY,ha⟩ := h.reflect_subclub hd hu hk hg hc hw s.property.1
      (s.property.2.trans hsub)
    exact ⟨⟨Y,hY,hy.trans s.property.2⟩,hy,ha⟩
  choose a ha ha' using aux
  let z : ℕ → Z := Nat.rec ⟨R,hR,Subset.rfl⟩ (fun _ => a)
  refine ⟨fun l => (z l).val,⟨antitone_nat_of_succ_le (fun l => ha (z l)),
    fun l => (z l).property.2,?_⟩,IsClub.iInter hcf hω (fun l => (z l).property.1)⟩
  intro l i U hU
  have hi := strictLimitPoints_subset_of_dirSupClosed
    (z (l+1)).property.1.dirSupClosed hU.strict_limit
  exact (ha' (z l)).panel (fun j => (hu.trans (hk j)).le) hi (ha (z l)) hU

end InfinitaryCombinatorics.PCF
