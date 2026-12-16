import InfinitaryCombinatorics.PCF.IntervalLanding

/-!
# All joint readings as actual cofinalities of original intervals
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

/-- No change of law in either direction. The factors really are the
original row, replicated across slots, not the smaller cofinalities. -/
theorem OrderedCutAssembly.interval_iff
    (w : OrderedCutAssembly k S i R e x Z H q s F) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
      IntervalScale (A := fun p : Point δ × ℕ => finStep (k p.1) (n+1)) P
        (fun p => F p.1) (jointCutOrdinal Z H q) τ := by
  have hreg (p : Point δ × ℕ) : (jointCutOrdinal Z H q p).cof.IsRegular := by
    rw [show (jointCutOrdinal Z H q p).cof = _ from congrFun (jointCutOrdinal_cof Z H q) p]
    exact (w.data.joint_bounds p).1
  refine (w.read hr hk he hp hl).trans (intervalScale_iff hp hreg ?_).symm
  have hn : P.Eventually fun p => ∀ r, sectionOrd F p.1 < jointCutOrdinal Z H q (p.1,r) ∧
      jointCutOrdinal Z H q (p.1,r) < (finStep (k p.1) (n+1)).ord :=
    hl _ (w.band he)
  exact P.eventually_mono hn fun p h => h p.2

theorem IntervalScale.extend {I : Type u} {A : I → Cardinal.{u}}
    {J L : Ideal I} {F : Section A} {g : I → Ordinal.{u}}
    (p : IntervalScale J F g τ) (h : J.Le L) : IntervalScale L F g τ := by
  obtain ⟨ht,hu,s,hi,hf,he⟩ := p
  letI := point_nonempty ht
  exact ⟨ht,h _ hu,s,fun _ _ hy => h _ (hi hy),fun x => h _ (hf x),he.mono h⟩

end InfinitaryCombinatorics.PCF
