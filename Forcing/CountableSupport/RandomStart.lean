import RandomStageSeed
import RandomZero
import SplitStart

/-! Extracting a ground cone from a successful trial starting at the empty row. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

/-- A miss throughout a generic yields a cone. Otherwise the
definable set witnessing a failure would be dense below p. -/
theoremₛ cone_of_filter (gen : Generic_d M D V D Ω) (gp : Ω p)
    (miss : ∀ r, Ω r → Miss_d pairs w E J x k j H r) :
    ∃ q, Below_d M D V D q p ∧
      ∀ r, M.mem r D → ent r q V → Miss_d pairs w E J x k j H r := by
  obtainₛ A,cut := ⟪r ∈ D | ¬ RandomCode.miss_sat_l(w,E,J,x,k,j,H,r)⟫ using pairs
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨r,gr,ra⟩ := gen.meets p gp A (by
    intro q qp
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨q,qp,?_⟩
    intro s hs sq
    apply Classical.byContradiction
    intro hit
    exact bad ⟨s,⟨hs,fun eq => KP.mem_irrefl_d kp D (eq ▸ hs),sq⟩,(cut s).mpr ⟨hs,hit⟩⟩)
  exact ((cut r).mp ra).2 (miss r gr)

/-- A constant list over the empty row starts the strict interval
theorem. Keep the same test H at all indices, with the first column
among those requested. -/
theoremₛ start (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (zero : ∀ x, ¬ M.mem x b) (row : Row_stage_d M b B R b)
    (fin : Row_stage_d M γ D V b) (link : Row_link_d pairs b B R D V)
    (base : Mstr_d M B R B N b) (kept : Master Z w b B R N E J x b)
    (interval : Interval Z w b b B R D V N E J x)
    (bank : Stock_d M w D V Q) (qn : M.mem Q N)
    (hp : M.mem p D) (pn : M.mem p N) (hn : M.mem H N)
    (jl : M.mem j l) (hl : M.mem l w)
    (seq : func F w W) (same : ∀ k a, ent k a F → tagged a p H l)
    (hq : M.mem H Q) (check : Check_d M b F θ) (nt : M.mem θ N) :
    ∃ r, Below_d M D V D r p ∧ ∃ k, M.mem k w ∧
      ∀ s, M.mem s D → ent s r V → Miss_d pairs w E J x k j H s := by
  have cut : M.IsRestrictionOf pairs b p b := ⟨(row_empty_l M (α := b) zero).graph, fun i s =>
    iff_of_false (fun ⟨v,_,hv⟩ => zero v hv) (fun hx => zero i hx.1)⟩
  obtain_dep ⟨K,quot⟩ := row_quot_exists_l zf row.base b D N
  obtain_dep ⟨τ,ct,name,_⟩ := zf_check_l M zf row.base p
  have refl := below_refl_l row.order row.base base.2.1
  have hit := row_quot_check_l zf row.order row.base quot hp pn row.base cut ct row.base refl.2.2
  have valid : Valid Z w b B R D V Q N b τ θ := by
    refine ⟨check_name_l M (check_range_l M zf) row.base check,?_⟩
    intro U gen gb L ez e chk r vr X val
    obtain ⟨all,inj⟩ := check_info Z row gen gb e chk
    have eq := inj (qval_unique_l vr (chk p τ ct))
    have early := qval_unique_l val (chk F θ check)
    subst r X
    refine ⟨⟨θ,nt,val⟩,⟨e W,image_function_l e inj all seq⟩,?_⟩
    intro k hk
    obtain_dep ⟨a,_,ka⟩ := seq.2.2 k hk
    exact ⟨p,H,l,(active_iff Z link gen hp row.base cut).mpr gb,pn,fin.order.refl p hp,
      hq,hn,hl,a,same k a ka,(image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 k a F).mp ka⟩
  obtain_dep ⟨q,ms,pre,low,_,ok⟩ := interval b base kept τ K quot name hit Q θ bank qn valid
  have dec : Row_dec_d pairs b B R b D N τ b p b τ :=
    ⟨hp,pn,row.base,cut,ct,refl,eq_force_refl_l row.order zf row.base name⟩
  have splice := row_splice_restore_l Z.1 (fin.rows q ms.1).graph (row_empty_l M (α := b) zero).graph pre.2
  have qp := low p b τ b dec refl q splice
  obtain_dep ⟨G,g,gq⟩ := internal_generic_l fin.order enum onto ms.1 ms.2.1
  have gp := g.upward q p gq hp qp
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l fin.order zf g (g.upward p b gp fin.base (fin.top p hp))
  obtain_dep ⟨k,p',H',l',hk,_,_,_,⟨a,tag,ka⟩,miss⟩ := ok G g gq e chk _ (chk F θ check)
  have ez := preserves_zfc_l fin.order Z g
  obtain ⟨rfl,rfl,rfl⟩ := RandomTree.tag_eq tag (same k a
    ((image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 k a F).mpr ka))
  obtain_dep ⟨r,rp,cone⟩ := cone_of_filter Z g gp (fun s gs => miss s gs j jl)
  exact ⟨r,rp,k,hk,cone⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
