import InfinitaryCombinatorics.PCF.PairFloor

/-!
# Joint laws of finite width over each owner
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

theorem LowCutAssembly.joint_width (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hp : P.IsProper)
    (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst))
    (hm : P.Eventually fun p => p.2 ≤ M (q p.1)) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) := by
  let a r := cutSubstitute (fun j => clipCut (v j) (H j)) H q (fun _ => r)
  have ha (r l) := (z.normalized.bound (fun _ => r) l).1
  apply (z.split hk he).cylinder.width_tcf
    (A := widthAssigned k R) (B := fun r p => a r p.1)
    (M := M) (g := Prod.snd) hp (split_cylinder_le hl) hm
    (fun p => rowArray_regular hr.aleph (p.1,aboveSlot R p.2 p.1))
    (fun r p => ha r p.1)
  intro j hj r
  have hd : (innerCutLaw x j).IsProper := Ideal.finiteSet_isProper.pushforward _
  have hz : (innerCutLaw x j).Eventually fun l => δ < a r l := by
    apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and
      (z.cells j hj) ((z.layers j hj).capped_floor hr.strict 0))
    intro l h'
    simp only [a,cutSubstitute,h'.1.1,cutProfile_clip]
    exact (hr.large _).trans (h'.2 _ (min_le_right _ _))
  exact stationCylinder_read hd (ha r) hr.uncountable.le (mk_ord_toType _).le hz
    (z.normalized.inner (fun _ => r) j hj)

end InfinitaryCombinatorics.PCF
