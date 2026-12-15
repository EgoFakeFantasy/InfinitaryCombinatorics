import InfinitaryCombinatorics.PCF.FloorProfileWitness

/-!
# Stationary uncapped row recovery on a persistent floor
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
theorem PersistentFloor.saturation (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d Y₀ ∧
      PcfProject.Stationary {i ∈ R | ∃ U τ a g, FloorProfileWitness k μ B Y₀ d i τ U a g} := by
  obtain ⟨Y,hy,A,hA,ha,hsub⟩ := h.stack hr hd hu hk hg hc (hRE.trans hED) hR
  refine ⟨Y,hy,?_⟩
  by_contra hn
  obtain ⟨X,hX,hx⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨i,U,τ,hU,ht⟩ := h (A ∩ X) (inter_subset_left.trans hA) (ha.inter hcf hX)
  have hi := strictLimitPoints_subset_of_dirSupClosed (ha.inter hcf hX).dirSupClosed
    (hU.enlarge (E := A ∩ X) fun _ h' => h'.1).strict_limit
  have hY : CutLaw (⋂ l, Y l) i U := hU.enlarge
    fun _ h' => hsub ⟨h'.1.1,h'.2⟩
  obtain ⟨W,hW⟩ := hy.stable hu hk hg hc hw hr.system hRE hdm hY ht
  obtain ⟨a,g,hg'⟩ := hW.profile_witness hy hdm hRE (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hw hr.system
    (fun n ν hν ho => hr.rows n ν hν (ho.mono (hRE.trans (hED.trans hr.sub))))
  exact hx i hi.2 ⟨hA hi.1,W,τ,a,g,hg'⟩

end InfinitaryCombinatorics.PCF
