import InfinitaryCombinatorics.PCF.HeightColumnLaw

/-!
# Read the pure values of each fixed source law before choosing any height filters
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


  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
def PureProfile (k : Point δ → Cardinal.{u}) (V : Point δ → Ideal (Point δ))
    (s : Point δ → ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  ∀ j n, HasTrueCofinality (frame (pairedRow k (fun _ => n.down)) (V j)) (length (s j n))

theorem TerminalPanel.pure (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) : ∃ s, PureProfile k V s := by
  choose z _ hz using fun j (n : ULift.{u} ℕ) => ultra_tcf_indexed
    (a := pairedRow k (fun _ => n.down))
    (fun t => rowArray_regular hk (t,n.down+1)) (h.law j).ultra
  exact ⟨z,hz⟩

theorem PureProfile.regular (h : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j)
    (hv : ∀ j, (V j).IsUltrafilterDual) (j n) : (s j n).IsRegular := by
  obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n.down))
    (fun t => rowArray_regular hk (t,n.down+1)) (hv j)
  exact unique_tcf _ ht (h j n) ▸ hρ

theorem PureProfile.heights (h : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hv : (V j).IsUltrafilterDual) (hL : FreeHeights L)
    (ht : HasTrueCofinality (frame (s j) L) (length ν)) :
    HasTrueCofinality (frame (rowArray k) (heightsOutside (V j) L)) (length ν) := by
  have hs (x) : #(ULift.{u} ℕ) < rowArray k x := by
    simp only [mk_uLift,mk_nat,lift_aleph0]
    rcases x with ⟨t,_|n⟩
    · exact (hk t).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk t).trans_lt (lt_finStep_succ _ _)
  exact fubini_tcf (rowArray_regular hk) hs (heightSlice (V j))
    (fun _ => hv.pushforward _)
    (fun n => (raw_height_iff hk hp hv _ _).mpr (h j n)) hL.ultra ht

end InfinitaryCombinatorics.PCF
