import InfinitaryCombinatorics.PCF.UncappedSiteSchedules

/-!
# On a persistent floor the scheduled construction occurs at stationarily many cuts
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
theorem PersistentFloor.schedules (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d Y₀ ∧
      PcfProject.Stationary {i ∈ R | ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V} := by
  obtain ⟨Y,hy,A,hA,ha,hsub⟩ := h.stack hr hd hu hk hg hc (hRE.trans hED) hR
  have hp := h.plateau hr hd hu hk hg hc (hRE.trans hED) hA ha
  obtain ⟨D',hD',hd'⟩ := hp.anchor_step hd hu hk hr.system
  refine ⟨Y,hy,?_⟩
  by_contra hn
  obtain ⟨X,hX,hx⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨i,U,τ,hU,ht⟩ := h ((A ∩ X) ∩ D') ((inter_subset_left.trans inter_subset_left).trans hA)
    ((ha.inter hcf hX).inter hcf hD')
  have hi := strictLimitPoints_subset_of_dirSupClosed (ha.inter hcf hX).dirSupClosed
    (hU.enlarge (E := A ∩ X) fun _ h' => h'.1.1).strict_limit
  have hY : CutLaw (terminalFloor k B A d ∩ D') i U := hU.enlarge
    fun _ h' => ⟨⟨h'.1.1.1,h'.2⟩,h'.1.2⟩
  obtain ⟨V,b,hv⟩ := hd' i U hY
  obtain ⟨Z,hz⟩ := hy.toPanelStack.site_schedule (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hw hr.system hRE hdm
    (hY.enlarge inter_subset_left) ht hsub hv
  exact hx i hi.2 ⟨hA hi.1,U,τ,Z,hz⟩

end InfinitaryCombinatorics.PCF
