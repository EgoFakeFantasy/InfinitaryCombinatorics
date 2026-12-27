import Formalizations.MeetingMADNegativeInner.NativeReadInterface
import Formalizations.MeetingMADNegativeInner.SlalomRichNative
import Formalizations.MeetingMADNegativeInner.NativeRowPrune
import Formalizations.MeetingMADNegativeInner.NativePacketTop

/-! Fit the actual all-node read tables into one same-minimum local
slalom per original successor row. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NodePacketRead_d / nodePacketRead_m (w C R H T x e b d v) in M using I :=
  ⟪∃ a j, kpair_sat_l(d,a,j) ∧
    (∃ m, entry_sat_l(j,m,b) ∧ v ∈ m) ∧
    ∀ y ∈ T, fseq_end_sat_l(w,y,x,a) →
      ∀ n, entry_sat_l(y,n,e) →
        (j ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(j,n)) →
        ∃ Q ∈ C, NodeCone_d(T,y,Q) ∧ Narrow.decides_sat_l(C,R,H,j,v,Q)⟫

variable {w A U K D S C R H T t e b x R₀ k r P : M.Domain}

theoremₛ node_packet_read_table (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T t)
    (addr : M.IsSetFunctionFromTo pairs e S w)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M b H)
    (bf : Narrow.Positive_d pairs w b)
    (reads : AllNodeReads_d M w C R H T t e)
    (hx : M.mem x T) (tx : M.MemberSubset t x)
    (row : PacketSuccRow_d pairs w D T x R₀) :
    ∃ P₀ V, M.IsCartesianProduct pairs P₀ R₀ w ∧ M.IsSetFunctionFromTo pairs V P₀ w ∧
      (∀ a j v m, TableValue_d M V a j v → Entry_d M j m b → M.mem v m) ∧
      ∀ a j v, TableValue_d M V a j v →
        ∀ y, M.mem y T → Fseq_end_d pairs w y x a →
          ∀ n, Entry_d M y n e → M.mem j n ∨ j=n →
            ∃ Q, M.mem Q C ∧ NodeCone_d M T y Q ∧ Narrow.Decides_d M C R H j v Q := by
  obtain_dep ⟨P₀,prod⟩ := ZF.exists_cartesianProduct zf pairs R₀ w
  let ρ := ((((((((Definable.nilEnv w).push w).push C).push R).push H).push T).push x).push e).push b
  let φ : BinarySchema 8 := {code := closedₛ nodePacketRead_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have law d v : φ.denote ρ d v ↔ NodePacketRead_d pairs w C R H T x e b d v :=
    readₛ nodePacketRead_sat_l pairs Z.1 ((ρ.push d).push v) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨V,vf,readV⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P₀) (Y := w) (by
    intro d hd
    obtain_dep ⟨a,ha,j,hj,daj⟩ := (prod d).mp hd
    obtain_dep ⟨_,y,hy,ext⟩ := (row a).mp ha
    have xy := Fseq_end_d.subset_l pairs ext
    have ty : M.MemberSubset t y := fun z hz => xy z (tx z hz)
    obtain_dep ⟨n,hn,yn⟩ := addr.2.2 y (tree.1.1 y hy)
    obtain_dep ⟨m,hm,jm⟩ := bf.1.2.2 j hj
    by_cases near : M.mem j n ∨ j=n
    · obtain_dep ⟨Q,hQ,cone,dec⟩ := reads y hy ty n hn yn
      obtain_dep ⟨v,hv,vdec⟩ := dec j near
      obtain_dep ⟨q,_,_,hit⟩ := vdec Q hQ (tab.refl Q hQ)
      refine ⟨v,hv,(law d v).mpr ⟨a,j,daj,⟨m,jm,valid q j v hit m jm⟩,?_⟩⟩
      intro y' hy' ext' n' yn' _
      have ey := fseq_end_rebuild_l pairs Z.1 ext ext'
      subst y'
      exact ⟨Q,hQ,cone,vdec⟩
    · obtain_dep ⟨v,hv⟩ := bf.2 j m jm
      refine ⟨v,(hw.isOrdinal kp).transitive m hm v hv,(law d v).mpr
        ⟨a,j,daj,⟨m,jm,hv⟩,?_⟩⟩
      intro y' hy' ext' n' yn' hnear
      have ey := fseq_end_rebuild_l pairs Z.1 ext ext'
      subst y'
      have en := addr.1.2 y n n' yn yn'
      subst n'
      exact (near hnear).elim)
  have unpack a j v (hit : TableValue_d M V a j v) :=
    show (∃ m, Entry_d M j m b ∧ M.mem v m) ∧
      (∀ y, M.mem y T → Fseq_end_d pairs w y x a → ∀ n, Entry_d M y n e →
        (M.mem j n ∨ j=n) →
          ∃ Q, M.mem Q C ∧ NodeCone_d M T y Q ∧ Narrow.Decides_d M C R H j v Q) from by
      obtain_dep ⟨d,daj,dv⟩ := hit
      obtain_dep ⟨a',j',dp,rest⟩ := (law d v).mp (readV d v dv)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M daj dp
      exact rest
  refine ⟨P₀,V,prod,vf,?_,?_⟩
  · intro a j v m hit jm
    obtain_dep ⟨m',jm',vm⟩ := (unpack a j v hit).1
    exact bf.1.1.2 j m' m jm' jm ▸ vm
  · intro a j v hit y hy ext n yn near
    exact (unpack a j v hit).2 y hy ext n yn
      near

#print axioms node_packet_read_table
end Formalizations.MeetingMADNegativeInner
