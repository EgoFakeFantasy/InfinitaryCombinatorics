import SacksMoves
import MillerPPoint

/-! Preservation of each checked P-point base by one Sacks factor. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

variable (M : Structure.{u}) in
set_predicate Settled_d / settled_m (A T H K D q) in M :=
  ⟪∃ X ∈ D, (∀ x ∈ X, denseBit_sat_l(A,T,H,x,q)) ∨
    (∀ x ∈ X, denseBit_sat_l(A,T,K,x,q))⟫

theoremₛ settle (hw : M.IsOmega w) (pos : poset) (base : PBase_d pairs w D)
    (bits : Bits M w A T H K) (hp : M.mem p A) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Settled_d M A T H K D q := by
  obtain_dep ⟨R,J,hr,rp,either,same⟩ := side Z hw base bits hp
  rcases either with rfl | rfl
  · obtain_dep ⟨q,hq,qr,X,xd,dense⟩ := fixed_side Z hw pos base bits hr same
    exact ⟨q,hq,bits.trans q R p hq hr hp qr rp,X,xd,.inl dense⟩
  obtain_dep ⟨q,hq,qr,X,xd,dense⟩ := fixed_side Z hw pos base bits.flip hr same
  exact ⟨q,hq,bits.trans q R p hq hr hp qr rp,X,xd,.inr dense⟩

include Z in
theoremₛ read_dense {U : M.Domain → Prop} (gen : Generic_d M A T A U)
    (hq : U q) (dense : DenseBit_d M A T H x q) :
    ∃ p, U p ∧ Entry_d M x p H := by
  obtainₛ E,cut := ⟪p ∈ A | entry_sat_l(x,p,H)⟫
  obtain_dep ⟨p,hp,pe⟩ := gen.meets q hq E (by
    intro v hv
    obtain_dep ⟨u,hu,uv,mark⟩ := dense v hv.1 hv.2.2
    exact ⟨u,⟨hu,fun e => KP.mem_irrefl_d kp A (e ▸ hu),uv⟩,(cut u).mpr ⟨hu,mark⟩⟩)
  exact ⟨p,hp,((cut p).mp pe).2⟩

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf A T A U

/-- The ultrafilter decisions come from fusion. The countable
lower bounds follow from proper covering, as in the Miller proof. -/
theoremₛ preserve_pbase (hw : M.IsOmega w) (pos : poset)
    (order : Cond_order_d M A T A) (gen : Generic_d M A T A U) (gs : U S)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M S a s → Qval_d M A T A U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (base : PBase_d pairs w D) : PBase_d (pairing ez) (e w) (e D) := by
  apply pbase_of_decisions Z hw base order (BinaryTree.proper Z hw pos) gen gs ez e chk full inj
  intro Y _
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := A) (R := T) (z := A) (U := U) Y
  obtain_dep ⟨H,K,bits,read⟩ := name_bits Z order w S t
  let ρ := (((((Definable.nilEnv w).push A).push T).push H).push K).push D
  let φ : UnarySchema 5 := {
    code := closedₛ settled_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p : φ.denote ρ p ↔ Settled_d M A T H K D p :=
    readₛ settled_sat_l M Z.1 (ρ.push p) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,hq,h⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨q,hq,qp,ok⟩ := settle Z hw pos base bits hp
    exact ⟨q,hq,qp,(rel q).mpr ok⟩)
  obtain_dep ⟨X,xd,either⟩ := (rel q).mp h
  have bit x (hx : M.mem x X) := read U gen gs e chk Y val x ((base.1 X xd).1 x hx)
  refine ⟨e X,(image_member_l e inj full).mpr xd,?_⟩
  rcases either with hit | miss
  · refine .inl fun y hy => ?_
    obtain ⟨x,hx,rfl⟩ := (full X y).mp hy
    exact (bit x hx).1.mpr (read_dense Z gen hq (hit x hx))
  refine .inr fun y hy => ?_
  obtain ⟨x,hx,rfl⟩ := (full X y).mp hy
  exact (bit x hx).2.mpr (read_dense Z gen hq (miss x hx))

end Sacks
end InfinitaryCombinatorics.CountableSupport
