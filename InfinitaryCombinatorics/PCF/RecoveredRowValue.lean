import InfinitaryCombinatorics.PCF.SiteValueBound

/-!
# Actual row equality, also on the profile of the same inner laws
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
theorem SameCappedValue.exact_below (h : SameCappedValue k μ n U W)
    (hk : ∀ t, ℵ₀ ≤ k t) (hw : W.IsUltrafilterDual)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) :
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν) := by
  obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => rowArray_regular hk (t,n+1)) hw
  have he := h _ _ hv ht
  rw [min_eq_right hl.le] at he
  have hlo : ρ ≤ μ := le_of_not_gt fun hρ => hl.ne (he.trans (min_eq_left hρ.le))
  exact (he.trans (min_eq_right hlo)).symm ▸ ht

def ReadsRowValue (k : Point δ → Cardinal.{u}) (n : ℕ) (ν : Cardinal.{u})
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ)) : Prop :=
  HasTrueCofinality (frame (pairedRow k (fun _ => n)) (U.fubini V)) (length ν) ∧
  ∀ a : Point δ → Cardinal.{u},
    (∀ j, HasTrueCofinality (frame (pairedRow k (fun _ => n)) (V j)) (length (a j))) →
    HasTrueCofinality (frame a U) (length ν)

theorem SameCappedValue.read_panel (h : SameCappedValue k μ n U (U.fubini V))
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t) (hu : U.IsUltrafilterDual)
    (hx : TerminalPanel k μ B R i U V b)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) : ReadsRowValue k n ν U V := by
  have ht := h.exact_below hk (hx.join hu).ultra hv hl
  refine ⟨ht,?_⟩
  intro a ha
  have hr (j) : (a j).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => rowArray_regular hk (t,n+1)) (hx.law j).ultra
    exact unique_tcf _ hρ' (ha j) ▸ hρ
  obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed hr hu
  have hf := fubini_tcf (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) (fun j => (hp j).trans (lt_finStep_succ _ _))
    V (fun x => (hx.law x).ultra) ha hu hγ
  exact unique_tcf _ hf ht ▸ hγ

end InfinitaryCombinatorics.PCF
