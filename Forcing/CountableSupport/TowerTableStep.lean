import TowerTables

/-! Coherent tables of finite approximations to the requests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

namespace Tables

variable (M : Structure.{u}) in
private set_predicate Old_d / old_m (A B F m j n) in M :=
  ⟪∃ f g, seen_sat_l(F,j,n,f) ∧ seen_sat_l(F,m,n,g) ∧ join_sat_l(A,B,j,m,n,f,g)⟫

private theoremₛ old (hw : M.IsOmega w) (mark : Markers pairs w p A H)
    (sp : Space pairs H D) (hs : inf s)
    (tr : Traces pairs w D i F s (Start_d M A B) (Join_d M A B))
    (hm : M.mem m i) (fu : fin U) (last : ∀ j, M.mem j U → M.mem j m ∨ j = m) :
    along s (fun n => ∀ j, M.mem j U → Old_d M A B F m j n) := by
  let ρ := ((((Definable.nilEnv w).push A).push B).push F).push m
  let φ : BinarySchema 4 := {
    code := closedₛ old_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j n : φ.denote ρ j n ↔ Old_d M A B F m j n :=
    readₛ old_sat_l M Z.1 ((ρ.push j).push n)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply finite_all Z hw fu φ ρ rel
  intro j hj
  rcases last j hj with lt | rfl
  · exact tr.links j m hm lt
  apply Along.mono Z (Along.both Z hw (on_set Z hw s) (tr.good _ hm))
  rintro n ⟨hn,g,mg,ok⟩
  obtain_dep ⟨h,_,nh⟩ := mark.width.2.2 n (hs.1 n hn)
  have fg := (sp n h g nh).mp (tr.cells _ n g mg)
  exact ⟨g,g,mg,mg,self Z fg.1 ok⟩

/-- Copy the longest requested prefix, then fill all remaining slots with
one value satisfying the new request and all the earlier ones. -/
private theoremₛ extend (hw : M.IsOmega w) (mark : Markers pairs w p A H)
    (sp : Space pairs H D) (tr : Traces pairs w D i F s (Start_d M A B) (Join_d M A B))
    (hm : M.mem m U) (nh : ent n h H) (ai : Seen_d M A i n a) (ah : M.mem a h)
    (bm : Seen_d M A m n b) (ba : M.mem b a)
    (all : ∀ j, M.mem j U → Old_d M A B F m j n)
    (xn : M.mem x n) (good : Request_d M B i x) (past : ∀ j, M.mem j U → Request_d M B j x) :
    ∃ g, Cell_d M D n g ∧ Start_d M A B i n g ∧
      ∀ j, M.mem j U → ∃ f, Seen_d M F j n f ∧ Join_d M A B j i n f g := by
  obtain_dep ⟨_,v,_,mv,_⟩ := all m hm
  have fv := (sp n h v nh).mp (tr.cells m n v mv)
  obtain_dep ⟨g,fg,copy,fill⟩ := splice Z fv xn b
  have high : ¬ sub a b := fun le => KP.mem_irrefl_d kp b (le b ba)
  refine ⟨g,(sp n h g nh).mpr fg,⟨a,x,ai,fill a ah high,good⟩,?_⟩
  intro j hj
  obtain_dep ⟨f,u,jf,mu,c,d,cj,dm,cd,same,run⟩ := all j hj
  have eq := Traces.single Z tr mu mv
  have eq' := Markers.single Z mark dm bm
  subst u d
  refine ⟨f,jf,c,a,cj,ai,fun k hk => ((hw.isOrdinal kp).mem (Markers.nat Z mark ai)).transitive b ba k
    (cd k hk),fun k y kc ky => copy k y (fun z hz => cd z (kc z hz)) (same k y kc ky),?_⟩
  intro k y ck _ ky
  have kh := fg.input_mem_of_pairMember ky
  by_cases kb : sub k b
  · obtain_dep ⟨z,_,kz⟩ := fv.2.2 k kh
    exact (fg.1.2 k z y (copy k z kb kz) ky) ▸ run k z ck kb kz
  exact (fg.1.2 k x y (fill k kh kb) ky) ▸ past j hj

theoremₛ step (hw : M.IsOmega w) (po : ord p) (mark : Markers pairs w p A H)
    (sp : Space pairs H D) (ok : Compatible pairs w p B) :
    Extensible pairs w w p D (Start_d M A B) (Join_d M A B) := by
  intro i F s hi hs sw tr U ui fu
  obtainₛ V,add := ⟪U ∪ {i}⟫
  have fv := ZF.finite_insert_l pairs zf hw fu add
  have vp : sub V p := fun j hj => ((add j).mp hj).elim
    (fun h => po.transitive i hi j (ui j h)) (fun e => e.symm ▸ hi)
  have hit := Along.restrict Z hw (Along.both Z hw (Markers.fits Z mark hi) (ok V vp fv)) sw
  by_cases ne : ∃ j, M.mem j U
  · obtain_dep ⟨m,hm,last⟩ := ZF.finite_max_l pairs zf hw (po.mem hi) fu ui ne
    have mi := ui m hm
    have lt := Markers.ordered Z mark (po.transitive i hi m mi) hi mi
    apply Along.mono Z (Along.both Z hw hit (Along.both Z hw (Along.restrict Z hw lt sw)
      (old Z hw mark sp hs tr mi fu last)))
    rintro n ⟨⟨⟨h,a,nh,ai,ah⟩,x,xn,all⟩,⟨b,c,bm,ci,bc⟩,links⟩
    have eq := Markers.single Z mark ci ai
    subst c
    exact extend Z hw mark sp tr hm nh ai ah bm bc links xn (all i ((add i).mpr (.inr rfl)))
      (fun j hj => all j ((add j).mpr (.inl hj)))
  apply Along.mono Z hit
  rintro n ⟨⟨h,a,nh,ai,ah⟩,x,xn,all⟩
  obtain_dep ⟨g,fg,read⟩ := ZF.exists_constantFunction zf pairs (source := h) xn
  exact ⟨g,(sp n h g nh).mpr fg,⟨a,x,ai,(read a x).mpr ⟨ah,rfl⟩,all i ((add i).mpr (.inr rfl))⟩,
    fun j hj => (ne ⟨j,hj⟩).elim⟩

theoremₛ tables (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (mark : Markers pairs w p A H) (spaces : Fibres pairs w D) (sp : Space pairs H D)
    (ok : Compatible pairs w p B) :
    ∃ s F, inf s ∧ Traces pairs w D p F s (Start_d M A B) (Join_d M A B) := by
  obtain_dep ⟨Q,R,rep⟩ := diagram Z (p := p) (q := Start_d M A B) (r := Join_d M A B) spaces (by
    intro X
    obtainₛ Q,read := ⟪z ∈ X | ∃ i n x, vertex_sat_l(z,i,n,x) ∧ start_sat_l(A,B,i,n,x)⟫
    exact ⟨Q,read⟩) (by
    intro Y
    obtainₛ R,read := ⟪b ∈ Y | ∃ u v, kpair_sat_l(b,u,v) ∧ ∃ i j n x y,
      vertex_sat_l(u,i,n,x) ∧ vertex_sat_l(v,j,n,y) ∧ join_sat_l(A,B,i,j,n,x,y)⟫
    exact ⟨R,read⟩)
  obtain_dep ⟨s,F,hs,_,tr⟩ := fuse Z hw pn closed (omega_live Z hw) spaces rep
    (step Z hw pn.1.1 mark sp ok)
  exact ⟨s,F,hs,tr⟩

end Tables

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
