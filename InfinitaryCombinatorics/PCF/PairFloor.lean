import InfinitaryCombinatorics.PCF.CylinderReadout

/-!
# The two fixed tables on station-height pairs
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

noncomputable section

def pairOwner (q : Point δ → Point δ) (p : Point δ × ℕ) : Point δ × ℕ := (q p.1,p.2)

def jointLow (v : Point δ → ℕ → Point δ → Cardinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) (p : Point δ × ℕ) :
    Cardinal.{u} :=
  cutProfile (clipCut (v (q p.1)) (H (q p.1))) (H (q p.1)) p.2 p.1

end

theorem CutRowData.pair_size (hr : CutRowData k μ G C) : #(Point δ × ℕ) ≤ δ := by
  have hδ : #(Point δ) = δ := mk_ord_toType _
  simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hδ]
  exact (mul_le_mul' le_rfl hr.uncountable.le).trans_eq (mul_eq_self hr.uncountable.le)

theorem LowCutAssembly.joint_bounds (z : LowCutAssembly k S i R e x v H q)
    (p : Point δ × ℕ) :
    (jointLow v H q p).IsRegular ∧ jointLow v H q p < k p.1 :=
  (z.normalized.layers _ (z.addr _)).bound _ _

theorem LowCutAssembly.joint_progressive (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    P.Eventually fun p => #(Point δ × ℕ) < jointLow v H q p := by
  have hh := z.owner_floor hr.strict he (fun _ => 0)
  have h' : P.Eventually fun p => ∀ r ≤ H (q p.1) p.1 + 1,
      k (x (q p.1) 0) < cutProfile (v (q p.1)) (H (q p.1)) r p.1 := hl _ hh
  apply P.eventually_mono h'
  intro p hp
  rw [jointLow,cutProfile_clip]
  exact (hr.pair_size.trans_lt (hr.large _)).trans (hp _ (min_le_right _ _))

end InfinitaryCombinatorics.PCF
