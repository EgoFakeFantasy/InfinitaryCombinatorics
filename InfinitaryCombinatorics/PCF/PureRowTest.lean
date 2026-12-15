import InfinitaryCombinatorics.PCF.DefectLawClosure

/-!
# A panel cannot introduce low-generator hits for the pure rows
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
def PureQuery (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (p : ℕ × Cardinal.{u}) (t : Point δ) : Prop :=
  p.2 < μ ∧ (t,p.1+1) ∈ B p.2

theorem pure_query_iff {p : ℕ × Cardinal.{u}} (hu : U.IsUltrafilterDual) :
    U.Eventually (PureQuery μ B p) ↔
      p.2 < μ ∧ U.Eventually fun t => (t,p.1+1) ∈ B p.2 := by
  constructor
  · intro h
    refine ⟨?_,U.eventually_mono h fun _ ht => ht.2⟩
    by_contra hn
    exact hu.1.not_eventually_of_forall_not (P := PureQuery μ B p) (fun _ ht => hn ht.1) h
  · rintro ⟨hl,he⟩
    exact U.eventually_mono he fun _ ht => ⟨hl,ht⟩

theorem TerminalPanel.pure_reflect (h : TerminalPanel k μ B R i U V b)
    {p : ℕ × Cardinal.{u}} (he : (U.fubini V).Eventually (PureQuery μ B p)) :
    U.Eventually (PureQuery μ B p) := by
  have hx := (Ideal.fubini_eventually_iff U V _).mp he
  apply U.eventually_mono (U.eventually_and h.anchored hx)
  rintro j ⟨⟨_,_,_,_,hV,ha⟩,hj⟩
  obtain ⟨hl,hh⟩ := (pure_query_iff hV.ultra).mp hj
  exact ⟨hl,ha _ _ hl hh⟩

theorem TerminalPanel.test_inclusion (h : TerminalPanel k μ B R i U V b)
    (hu : U.IsUltrafilterDual) :
    RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) (U.fubini V) := by
  intro p hp'
  exact ((h.join hu).ultra.small_iff_not_eventually _).mpr
    (fun he => (hu.small_iff_not_eventually _).mp hp' (h.pure_reflect he))

end InfinitaryCombinatorics.PCF
