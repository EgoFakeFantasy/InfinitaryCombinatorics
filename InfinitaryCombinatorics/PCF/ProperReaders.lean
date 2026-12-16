import InfinitaryCombinatorics.PCF.ReaderReflection

/-!
# All capped selectors retain the exact proper ideal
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

theorem LowCutAssembly.proper_capped_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => h l ≤ H (q l) l + 1) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  have ha (l) : (widthAssigned k R (q l,h l)).IsRegular :=
    rowArray_regular hr.aleph (q l,aboveSlot R (h l) (q l))
  have hb (l) : (widthProfile v H q h l).IsRegular :=
    ((z.layers (q l) (z.addr l)).bound (h l) l).1
  have hpa : U.Eventually fun l => #(Point δ) < widthAssigned k R (q l,h l) :=
    U.eventually_of_forall fun l =>
      (hr.size _).trans (base_lt_horizontalRow k (aboveSlot R (h l) (q l)) (q l))
  have hpb : U.Eventually fun l => #(Point δ) < widthProfile v H q h l := by
    have hm := z.owner_floor hr.strict he (fun _ => 0)
    exact U.eventually_mono (U.eventually_and hz
      (show U.Eventually fun l => ∀ r ≤ H (q l) l + 1,
          k (x (q l) 0) < cutProfile (v (q l)) (H (q l)) r l from hle _ hm))
      fun _ hh => (hr.size _).trans (hh.2 _ hh.1)
  refine (tcf_iff_on_extensions ha hpa hu).trans
    (Iff.trans ?_ (tcf_iff_on_extensions hb hpb hu).symm)
  exact forall_congr' fun V => forall_congr' fun hv => forall_congr' fun hv' =>
    z.capped_iff hr hj he hv (fun _ h' => hv' _ (hle _ h')) (hv' _ hz)

end InfinitaryCombinatorics.PCF
