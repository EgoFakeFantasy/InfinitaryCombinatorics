import InfinitaryCombinatorics.PCF.OrderedCutAssembly

/-!
# Actual ordinal endpoints for joint laws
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

open OrdinalProduct

/-- Zero reads the top of the finite band. A positive slot reads its
own cut when available, otherwise the last cut in the same band. -/
def jointCutOrdinal (Z : Point δ → ℕ → Point δ → Ordinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) (p : Point δ × ℕ) : Ordinal.{u} :=
  match p.2 with
  | 0 => Z (q p.1) (H (q p.1) p.1) p.1
  | r+1 => Z (q p.1) (min r (H (q p.1) p.1)) p.1

theorem jointCutOrdinal_cof (Z : Point δ → ℕ → Point δ → Ordinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) :
    (fun p => (jointCutOrdinal Z H q p).cof) =
      jointLow (fun j r l => (Z j r l).cof) H q := by
  funext p
  rcases p with ⟨l,_|r⟩
  · simp only [jointCutOrdinal,jointLow,cutProfile,clipCut,min_self]
  rfl

variable {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

theorem OrderedCutAssembly.band
    (w : OrderedCutAssembly k S i R e x Z H q s F)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).Eventually fun l => ∀ r : ℕ,
      sectionOrd F l < jointCutOrdinal Z H q (l,r) ∧
      jointCutOrdinal Z H q (l,r) < (finStep (k l) (n+1)).ord := by
  have hE : K.Eventually fun j => j ∈ range e :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono hE
  intro j hj
  obtain ⟨z,_,_,hz⟩ := (w.ordered j hj).bounds
  apply (innerCutLaw x j).eventually_mono
    ((innerCutLaw x j).eventually_and (w.data.cells j hj) hz)
  rintro l ⟨⟨hq,_⟩,hl⟩
  have bb (r) (hr : r ≤ H j l) : sectionOrd F l < Z j r l ∧
      Z j r l < (finStep (k l) (n+1)).ord :=
    ⟨(hl r hr).1,(hl r hr).2.1.trans_lt (Ordinal.ToType.mk.symm (s j (z r) l)).property⟩
  rintro (_|r)
  · simpa only [jointCutOrdinal,hq] using bb _ le_rfl
  simpa only [jointCutOrdinal,hq] using bb _ (min_le_right r (H j l))

end InfinitaryCombinatorics.PCF
