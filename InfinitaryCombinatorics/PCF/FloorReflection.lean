import InfinitaryCombinatorics.PCF.FloorReadoutSlab

/-!
# A club-level alternative before choosing any defect law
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

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def PersistentFloor (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (d : ℕ) : Prop :=
  ∀ Y ⊆ R, IsClub Y → ∃ i U τ, CutLaw (terminalFloor k B Y d) i U ∧ TerminalDefect k μ U τ

def EscapingFloors (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw R i U → TerminalDefect k μ U τ → ¬ OnOneFloor k B R i τ

theorem persistentFloor_or_escape (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hR : IsClub R) (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) :
    (∃ d, PersistentFloor k μ B R d) ∨ ∃ T ⊆ R, IsClub T ∧ EscapingFloors k μ B T := by
  classical
  by_cases hh : ∃ d, PersistentFloor k μ B R d
  · exact Or.inl hh
  have aux (d) : ∃ Y ⊆ R, IsClub Y ∧ ¬ ∃ i U τ, CutLaw (terminalFloor k B Y d) i U ∧
      TerminalDefect k μ U τ := by
    by_contra! hn
    exact hh ⟨d,hn⟩
  choose Y _ hY ha using aux
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  refine Or.inr ⟨R ∩ ⋂ d, Y d,inter_subset_left,hR.inter hcf (IsClub.iInter hcf hω hY),?_⟩
  rintro i U τ _ ht ⟨d,V,hV,hv⟩
  exact ha d ⟨i,V,τ,hV.enlarge fun _ hx => ⟨mem_iInter.mp hx.1.2 d,hx.2⟩,
    ht.below,ht.missing,hv⟩

theorem PersistentFloor.stationary (h : PersistentFloor k μ B R d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hT : T ⊆ R) (ht : IsClub T) :
    PcfProject.Stationary (terminalFloor k B T d) := by
  by_contra hn
  obtain ⟨A,hA,ha⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨i,U,τ,hU,_⟩ := h (T ∩ A) (inter_subset_left.trans hT) (ht.inter hcf hA)
  exact hU.ultra.1.not_eventually_false
    (U.eventually_mono hU.sites fun t hx => ha t hx.1.1.2 ⟨hx.1.1.1,hx.1.2⟩)

end InfinitaryCombinatorics.PCF
