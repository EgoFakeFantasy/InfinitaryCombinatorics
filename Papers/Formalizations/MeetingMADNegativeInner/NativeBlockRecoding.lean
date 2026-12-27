import Formalizations.MeetingMADNegativeInner.NativePackedTable
import SlalomReading

/-! A fixed positive width suffices for the full native Laver property.
Regroup arbitrary divergent widths into finite prefix blocks; pack an
actual bounded table, apply the fixed-width receiver once, and decode
the resulting possible-word tables. The possibly nonstandard initial
block is decided by actual internal finite-prefix choice. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

def NativeFixedWidthCapture (I : kpair_convention_l.Interpretation M) (w c D V : M.Domain) : Prop :=
  ∀ a, Narrow.Positive_d I w a → ∀ H, Bounding.Table M w D V H → Narrow.Valid M a H →
    ∀ p, M.mem p D → ∃ q, M.mem q D ∧ Entry_d M q p V ∧
      ∀ i k m, Entry_d M i k c → Entry_d M i m a → ∃ t, Narrow.Possible_d I D V H q i k m t

variable (M : Structure.{u}) in
set_predicate DecodeWordDigit_d / decodeWordDigit_m (E t i m r x) in M :=
  ⟪∀ y z, entry_sat_l(r,y,t) → WidthCoding.readsDigit_sat_l(E,i,z,y) → z ∈ m →
    Formula.satisfies_extensionalEq_iff_eq(x,z)⟫

variable {w E t i k m b v : M.Domain}

/-- Decode a packed candidate word at a fixed digit. Invalid codes or
codes without this digit receive any legitimate fallback letter; all
legitimate decoded digits are retained in their same slots. -/
theorem decode_possible_word (codes : WidthCoding.Codes pairs w E)
    (fn : M.IsSetFunctionFromTo pairs t k v) (sub : M.MemberSubset k b)
    (pos : ∃ x, M.mem x m) :
    ∃ F, M.IsSetFunctionFromTo pairs F b m ∧ ∀ r y x,
      Entry_d M r y t → WidthCoding.ReadsDigit_d M E i x y → M.mem x m → Entry_d M r x F := by
  let ρ := ((((Definable.nilEnv E).push E).push t).push i).push m
  let φ : BinarySchema 4 := {code := closedₛ decodeWordDigit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read r x : φ.denote ρ r x ↔ DecodeWordDigit_d M E t i m r x :=
    readₛ decodeWordDigit_sat_l M Z.1 ((ρ.push r).push x) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=b) (Y:=m) (by
    intro r rb
    by_cases good : ∃ y x, Entry_d M r y t ∧ WidthCoding.ReadsDigit_d M E i x y ∧ M.mem x m
    · obtain ⟨y,x,ry,digit,xm⟩ := good
      exact ⟨x,xm,(read r x).mpr (fun y' z ry' d' _ => WidthCoding.unique_digit Z codes digit
        (fn.1.2 r y' y ry' ry ▸ d'))⟩
    · obtain ⟨x,xm⟩ := pos
      exact ⟨x,xm,(read r x).mpr (fun y z ry digit zm => (good ⟨y,z,ry,digit,zm⟩).elim)⟩)
  refine ⟨F,ff,fun r y x ry digit xm => ?_⟩
  obtain ⟨z,zm,rz⟩ := ff.2.2 r (sub r (fn.input_mem_of_pairMember ry))
  exact ((read r z).mp (law r z rz) y x ry digit xm) ▸ rz

variable {a h D V H c W : M.Domain}

/-- From one actual fixed-width receiver, obtain actual row candidates
for any positive divergent width. This is the stronger form before
assembling the rows into a single ground slalom. -/
theorem native_arbitrary_width_rows (hw : M.IsOmega w) (cost : Narrow.Positive_d pairs w c)
    (fixed : NativeFixedWidthCapture pairs w c D V) (pos : Narrow.Positive_d pairs w a)
    (width : Narrow.Budget_d pairs w h) (table : Bounding.Table M w D V H)
    (valid : Narrow.Valid M a H) {p : M.Domain} (pd : M.mem p D) :
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧
      ∀ i k m, Entry_d M i k h → Entry_d M i m a → ∃ t, Narrow.Possible_d pairs D V H q i k m t := by
  obtain ⟨E,codes⟩ := WidthCoding.codes Z hw
  obtain ⟨L,J,plan⟩ := WidthCoding.blocks Z hw width.1.1 cost.1 width.2
  obtain ⟨b,H',bp,packed,pvalid,pread⟩ := pack_bounded_table Z hw pos plan.lengths codes table valid
  obtain ⟨q,qd,qp,rows⟩ := fixed b bp H' packed pvalid p pd
  -- Decide the entirety of the one exceptional block (index zero)
  -- by one actual finite-prefix witness; not by external finite steps.
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨v₀,vw₀,ov₀⟩ := plan.lengths.2.2 o ow
  obtain ⟨f,ff,decide⟩ := Bounding.choose_answers Z hw table qd
  obtain ⟨q',qd',q'q,all₀⟩ := decide v₀ vw₀
  refine ⟨q',qd',table.trans q' q p qd' qd pd q'q qp,fun i k m ik im => ?_⟩
  have iw := width.1.1.input_mem_of_pairMember ik
  have mw := pos.1.output_mem_of_pairMember im
  obtain ⟨j,jw,ij⟩ := plan.index.2.2 i iw
  by_cases nonempty : ∃ r, M.mem r j
  · obtain ⟨d,dw,jd⟩ := cost.1.2.2 j jw
    obtain ⟨r,rw,jr⟩ := bp.1.2.2 j jw
    obtain ⟨u,uf,pred⟩ := rows j d r jd jr
    have dk := plan.room i j k d ij nonempty ik jd
    have sub : M.MemberSubset d k := (hw.members_areOrdinals kp k (width.1.1.output_mem_of_pairMember ik)).transitive d dk
    obtain ⟨t,tf,decode⟩ := decode_possible_word Z codes uf sub (pos.2 i m im)
    refine ⟨t,tf,fun s sd sq' => ?_⟩
    have sq := table.trans s q' q sd qd' qd sq' q'q
    obtain ⟨p,pd,ps,l,y,ly,mark⟩ := pred s sd sq
    obtain ⟨v,z,jv,zf',zy,mk⟩ := pread p j y mark
    have iv := plan.covered i j v ij jv
    obtain ⟨x,xw,ix⟩ := zf'.2.2 i iv
    have realMark := mk i iv x ix
    have xm := valid p i x realMark m im
    exact ⟨p,pd,ps,l,x,decode l y x ly ⟨z,zy,ix⟩ xm,realMark⟩
  · have eq : j = o := Z.1.eq_of_same_members j o (fun x => iff_of_false (fun h => nonempty ⟨x,h⟩) (empty x))
    subst j
    have iv := plan.covered i o v₀ ij ov₀
    obtain ⟨x,xw,ix⟩ := ff.2.2 i iw
    have marked := all₀ i iv x ix
    have xm := valid q' i x marked m im
    obtain ⟨t,tf,constant⟩ := ZF.exists_constantFunction zf pairs (source:=k) xm
    refine ⟨t,tf,fun r rd rq' => ?_⟩
    obtain ⟨s,sk⟩ := width.1.2 i k ik
    exact ⟨r,rd,table.refl r rd,s,x,(constant s x).mpr ⟨sk,rfl⟩,table.down q' r qd' rd rq' i x marked⟩

/-- Exact actual Laver capture property for all ground spaces of
positive divergent width, derived from the fixed-cost localizer. -/
theorem native_captures_of_fixed_width (hw : M.IsOmega w) (cost : Narrow.Positive_d pairs w c)
    (fixed : NativeFixedWidthCapture pairs w c D V) (pos : Narrow.Positive_d pairs w a)
    (width : Narrow.Budget_d pairs w h) (space : Narrow.Space_d pairs w a h W) :
    Narrow.Captures M w a W D V := by
  intro H table valid p pd
  obtain ⟨q,qd,qp,rows⟩ := native_arbitrary_width_rows Z hw cost fixed pos width table valid pd
  exact ⟨q,qd,qp,Narrow.assemble Z hw pos width space rows⟩

/-- The genuine extension assertion used by the native countable-support
Laver preservation theorem. A fixed-width capture certificate now
receives every old test, in the actual generic extension. -/
theorem native_captured_of_fixed_width (hw : M.IsOmega w) (cost : Narrow.Positive_d pairs w c)
    (fixed : NativeFixedWidthCapture pairs w c D V) {b X : M.Domain} {U : M.Domain → Prop}
    (O : Cond_order_d M D V D) (gen : Generic_d M D V D U) (gb : U b)
    (ez : (extension_l M zf D V D U).Models ZFC) (e : M.Domain → (extension_l M zf D V D U).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (all : ∀ a y, (extension_l M zf D V D U).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) (family : Narrow.Tests_d pairs w X) :
    Narrow.Captured_d (pairing ez) (e w) (e X) := by
  apply Narrow.captured_of_tables Z hw O gen gb ez e chk all inj family
  rintro a W ⟨pos,h,width,space⟩
  exact native_captures_of_fixed_width Z hw cost fixed pos width space

end Formalizations.MeetingMADNegativeInner
