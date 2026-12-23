import Formalizations.UniversalNull.StandardMesh

/-! Each unit real of a standard model denotes the unique point in
its closed intervals. Neither the points themselves nor a sequence
converging to one need be chosen as extra parameters of the model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

open Samples

theorem remove_mesh_error {x y c : ℝ}
    (g : ∀ n : ℕ, n * x ≤ n * y + c) : x ≤ y := by
  by_contra! h
  obtain ⟨n,e⟩ := exists_nat_gt (c / (x-y))
  have t := (div_lt_iff₀ (sub_pos.mpr h)).mp e
  linarith [g n]

variable {V : StandardWorld.{u}} {a b : V.model.Domain}

namespace StandardWorld.unitCode

variable (h : V.unitCode a)

def endpoints (n : ℕ) : ℝ := h.digit n / (n : ℝ)

theorem endpoint_le (n : ℕ) : h.endpoints n ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl|p
  · simp [endpoints]
  rw [endpoints,div_le_iff₀ (by positivity : (0:ℝ) < n),one_mul]
  exact_mod_cast h.cap n

def value : ℝ := sSup (Set.range h.endpoints)

theorem value_le_of {x : ℝ} (g : ∀ n, h.endpoints n ≤ x) : h.value ≤ x := by
  exact csSup_le (range_nonempty _) fun _ ⟨n,e⟩ => e ▸ g n

theorem endpoint_lower (n : ℕ) : h.endpoints n ≤ h.value :=
  le_csSup ⟨1,by rintro _ ⟨k,rfl⟩; exact h.endpoint_le k⟩ (mem_range_self n)

theorem bounds : 0 ≤ h.value ∧ h.value ≤ 1 :=
  ⟨by simpa [endpoints] using h.endpoint_lower 0,h.value_le_of h.endpoint_le⟩

theorem enclosure (n : ℕ) :
    (h.digit n : ℝ) ≤ n * h.value ∧ n * h.value ≤ (h.digit n : ℝ) + 1 := by
  rcases n.eq_zero_or_pos with rfl|p
  · have e : h.digit 0 = 0 := Nat.eq_zero_of_le_zero (h.cap 0)
    simp [e]
  have l : (0:ℝ) < n := by positivity
  constructor
  · rw [mul_comm]
    exact (div_le_iff₀ l).mp (h.endpoint_lower n)
  rw [mul_comm,← le_div_iff₀ l]
  apply h.value_le_of
  intro m
  rcases m.eq_zero_or_pos with rfl|w
  · simp only [endpoints,Nat.cast_zero,div_zero]
    positivity
  rw [endpoints,div_le_div_iff₀ (by positivity : (0:ℝ) < m) l]
  exact_mod_cast h.compare m n

theorem value_eq {x : ℝ} (p : ∀ n : ℕ, (h.digit n : ℝ) ≤ n*x ∧ n*x ≤ (h.digit n : ℝ)+1) :
    h.value = x := by
  apply le_antisymm
  · exact remove_mesh_error (c := 1) fun n => by linarith [(h.enclosure n).2,(p n).1]
  exact remove_mesh_error (c := 1) fun n => by linarith [(h.enclosure n).1,(p n).2]

theorem positive : NonzeroValue_d V.model a ↔ 0 < h.value := by
  constructor
  · rintro ⟨i,j,m,k,p⟩
    obtain ⟨n,rfl,rfl⟩ := h.read_entry m
    obtain ⟨l,r,_⟩ := V.check_cases p
    have g : (0:ℝ) < h.digit n := by exact_mod_cast (Nat.zero_le l).trans_lt r
    exact pos_of_mul_pos_right (g.trans_le (h.enclosure n).1) (by positivity : (0:ℝ) ≤ n)
  intro p
  by_contra t
  apply p.not_ge
  apply remove_mesh_error (c := 1)
  intro n
  have z : h.digit n = 0 := Nat.eq_zero_of_not_pos fun a =>
    t ⟨_,_,h.entry n,_,V.lt_check a⟩
  simpa [z] using (h.enclosure n).2

theorem order (g : V.unitCode b) : ValueLE_d V.model a b ↔ h.value ≤ g.value := by
  rw [Mesh.value_le (Z := V.zfc) (hw := V.windows.1) h g]
  constructor
  · intro a
    apply remove_mesh_error (c := 2)
    intro n
    have e := a (n : V.grid)
    rw [h.digit_eq,g.digit_eq] at e
    have k : h.digit n ≤ g.digit n + 1 := by exact_mod_cast e
    have v : (h.digit n : ℝ) ≤ g.digit n + (1:ℝ) := by exact_mod_cast k
    linarith [(h.enclosure n).2,(g.enclosure n).1]
  intro l i
  obtain ⟨n,rfl⟩ := V.grid_all i
  rw [h.digit_eq,g.digit_eq]
  have e : (h.digit n : ℝ) ≤ g.digit n + (1:ℝ) := by
    linarith [(h.enclosure n).1,(g.enclosure n).2,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n)]
  have k : h.digit n ≤ g.digit n + 1 := by exact_mod_cast e
  exact_mod_cast k

end StandardWorld.unitCode

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
