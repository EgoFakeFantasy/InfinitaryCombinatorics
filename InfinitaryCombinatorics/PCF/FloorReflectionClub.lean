import InfinitaryCombinatorics.PCF.FloorReflection

/-!
# Reflecting at a defect carried by exactly the persistent floor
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
theorem PersistentFloor.reflected (h : PersistentFloor k μ B R d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hT : T ⊆ R)
    (ht : IsClub T) (hx : TracePlateau k μ B (terminalFloor k B T d) d) :
    ∃ i ∈ T, ∃ U τ, CutLaw (terminalFloor k B T d) i U ∧ TerminalDefect k μ U τ ∧
      ∃ Y, i ∈ Y ∧ CutLaw Y i U ∧ TerraceReflection k μ B (terminalFloor k B T d) Y := by
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨A,hA,ha⟩ := row_anchor_club hd hu hk hB hx.stationary hx.rows
  have hta := ht.inter hcf hA
  obtain ⟨i,U,τ,hU,hv⟩ := h (T ∩ A) (inter_subset_left.trans hT) hta
  have hi := strictLimitPoints_subset_of_dirSupClosed hta.dirSupClosed
    (hU.enlarge (E := T ∩ A) (fun _ hy => hy.1)).strict_limit
  let Y := insert i (terminalFloor k B (T ∩ A) d ∩ Iio i)
  have hy : CutLaw Y i U :=
    ⟨hU.ultra,U.eventually_mono hU.sites fun _ hz => ⟨Or.inr hz,hz.2⟩,hU.finalSeg⟩
  have hY (t) (ht' : t ∈ Y) : t ∈ A ∧ t ≤ i := by
    rcases ht' with (rfl | hn)
    · exact ⟨hi.2,le_rfl⟩
    exact ⟨hn.1.1.2,le_of_lt hn.2⟩
  refine ⟨i,hi.1,U,τ,hU.enlarge (fun _ hz => ⟨hz.1.1,hz.2⟩),hv,Y,Or.inl rfl,hy,?_⟩
  intro t ht' j hj hjt
  have hj' : j ∈ terminalFloor k B (T ∩ A) d ∩ Iio i :=
    (show j = i ∨ _ from hj).resolve_left (hjt.trans_le (hY _ ht').2).ne
  exact ⟨_,Subset.rfl,d,hx,ha t (hY _ ht').1 j
    ⟨⟨hj'.1.1.1,hj'.1.2⟩,hj'.1.1.2⟩ hjt⟩

end InfinitaryCombinatorics.PCF
