import RecordTree

/-! Strict record values on arbitrary finite sequences. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

section
variable (M : Structure.{u})

/-- Strict record values. No monotonicity of the underlying word is assumed. -/
set_predicate Peak_d / peak_m (w t x) in M :=
  ⟪∃ i ∈ w, entry_sat_l(i,x,t) ∧ ∀ j ∈ i, ∃ y ∈ x, entry_sat_l(j,y,t)⟫

set_predicate Safe_d / safe_m (w Y n t) in M :=
  ⟪∀ x ∈ w, peak_sat_l(w,t,x) → x ∉ n → x ∈ Y⟫

end

theorem safe_prefix (sub : M.MemberSubset s t) (ok : Safe_d M w Y n t) :
    Safe_d M w Y n s := by
  rintro x hx ⟨i,hi,ix,low⟩
  apply ok x hx
  refine ⟨i,hi,BaireCategory.entry_le sub ix,fun j ji => ?_⟩
  obtain_dep ⟨y,yx,jy⟩ := low j ji
  exact ⟨y,yx,BaireCategory.entry_le sub jy⟩

/-- If the first appended digit exceeds a and the extension is
bounded by b, each new record lies in the selected interval [a,b). -/
theoremₛ extend (hw : M.IsOmega w) (words : Fseq_space_d pairs w w S)
    (ok : Safe_d M w Y n s) (app : Fseq_end_d pairs w u s m)
    (vt : M.mem v S) (uv : M.MemberSubset u v)
    (bound : ∀ j x, Entry_d M j x v → M.mem x b)
    (am : M.mem a m) (hit : ∀ x, M.mem x b → ¬ M.mem x a → M.mem x Y) :
    Safe_d M w Y n v := by
  obtain_dep ⟨_,_,fn⟩ := (words v).mp vt
  have sv := Miller.go (Fseq_end_d.subset_l pairs app) uv
  obtain_dep ⟨_,k,last⟩ := app
  have len := last.prefix_sequence
  have km := BaireCategory.entry_le uv last.last_value
  have o := hw.isOrdinal kp
  rintro x hx ⟨i,hi,ix,earlier⟩ out
  rcases o.compare_eq_l Z.1 hi len.1 with e | ik | ki
  · subst i
    have eq := fn.1.2 k m x km ix
    subst x
    exact hit m (bound k m km) (fun ma => KP.mem_irrefl_d kp m
      ((o.mem hx).transitive a am m ma))
  · obtain_dep ⟨z,iz⟩ := (len.2.2.2 i).mp ik
    have eq := fn.1.2 i z x (BaireCategory.entry_le sv iz) ix
    subst z
    refine ok x hx ⟨i,hi,iz,fun j ji => ?_⟩ out
    obtain_dep ⟨y,yx,jy⟩ := earlier j ji
    obtain_dep ⟨r,jr⟩ := (len.2.2.2 j).mp ((o.mem len.1).transitive i ik j ji)
    exact ⟨y,yx,fn.1.2 j r y (BaireCategory.entry_le sv jr) jy ▸ jr⟩
  obtain_dep ⟨y,yx,ky⟩ := earlier k ki
  have mx : M.mem m x := (fn.1.2 k y m ky km) ▸ yx
  have ax := (o.mem hx).transitive m mx a am
  exact hit x (bound i x ix) fun xa => KP.mem_irrefl_d kp x ((o.mem hx).transitive a ax x xa)

/-- A split above a word has an immediate extension adding a
record larger than any prescribed threshold. -/
theoremₛ new_record (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    (hp : M.mem p A) (hn : M.mem n w) :
    ∃ u, M.mem u p ∧ ∃ m, M.mem m w ∧ M.mem n m ∧ Peak_d M w u m := by
  have tr := tree Z pos hp
  obtain_dep ⟨o,ho,_⟩ := tr.2.1
  obtain_dep ⟨t,ht,_,split⟩ := tr.2.2 o ho
  obtain_dep ⟨a,ha,bd⟩ := BaireCategory.word_bound Z hw pos.miller.1 (tr.1.1 t ht)
  obtain_dep ⟨b,hb,nb,ab⟩ := above_two Z hw hn ha
  obtain_dep ⟨m,hm,bm,u,hu,app⟩ := split b hb
  have tu := Fseq_end_d.subset_l pairs app
  obtain_dep ⟨_,k,last⟩ := app
  have o' := hw.isOrdinal kp
  refine ⟨u,hu,m,hm,(o'.mem hm).transitive b bm n nb,
    k,last.prefix_sequence.1,last.last_value,fun j jk => ?_⟩
  obtain_dep ⟨y,jy⟩ := (last.prefix_sequence.2.2.2 j).mp jk
  exact ⟨y,(o'.mem hm).transitive b bm y ((o'.mem hb).transitive a ab y (bd j y jy)),
    BaireCategory.entry_le tu jy⟩

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
