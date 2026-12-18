import StemInduction

/-! Color all determined rows with a countable family of finite patterns. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Reply_d / reply_m (F K b p i s) in M using J :=
  ⟪∃ x, entry_sat_l(i,x,p) ∧ assigned_sat_l(F,K,b,p,i,x,s)⟫

theoremₛ assign_code (row : Row_d M I p) (supp : Row_supp_d pairs false w p)
    (codes : ∀ A, M.MemberSubset A I → fin A →
      ∀ g, M.IsSetFunctionFromTo pairs g A S →
        ∃ c, M.mem c L ∧ ∀ i s, ent i s g → Answer_d M E c i s)
    (good : Determined_d pairs F K b S p) :
    ∃ c, M.mem c L ∧ Marked_d pairs F K b S E c p := by
  obtain_dep ⟨A,dom,fa⟩ := supp
  have sub : M.MemberSubset A I := by
    intro i hi
    obtain_dep ⟨x,ix⟩ := (dom i).mp hi
    exact row.domain i x ix
  let ρ := ((((Definable.nilEnv F).push F).push K).push b).push p
  let φ : BinarySchema 4 := {
    code := closedₛ reply_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i s : φ.denote ρ i s ↔ Reply_d pairs F K b p i s :=
    readₛ reply_sat_l pairs Z.1 ((ρ.push i).push s)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := S) (by
    intro i hi
    obtain_dep ⟨x,ix⟩ := (dom i).mp hi
    obtain_dep ⟨s,hs,key⟩ := good i x ix
    exact ⟨s,hs,(rel i s).mpr ⟨x,ix,key⟩⟩)
  obtain_dep ⟨c,hc,ans⟩ := codes A sub fa g fg
  refine ⟨c,hc,?_⟩
  intro i x ix
  obtain_dep ⟨s,hs,is'⟩ := fg.2.2 i ((dom i).mpr ⟨x,ix⟩)
  obtain_dep ⟨y,iy,key⟩ := (rel i s).mp (read i s is')
  have eq := row.functional i x y ix iy
  subst y
  exact ⟨s,hs,key,ans i s is'⟩

theoremₛ centered_of_pieces (hw : M.IsOmega w) (power : pow P w)
    (labels : M.IsSetInjectionFromTo pairs E I P) (count : card S w)
    (st : Row_stage_d M I D V b) (empty : ∀ x, ¬ M.mem x b)
    (finite : ∀ p, M.mem p D → Row_supp_d pairs false w p)
    (good : Pieces_d pairs F K b S E D V) : Sigma_d pairs w D V := by
  obtain_dep ⟨L,size,codes⟩ := patterns Z hw power labels count
  obtainₛ Q,pq := ⟪𝒫(D)⟫
  obtainₛ f,fn,read := ⟪c ∈ L ↦ A ∈ Q | ∀ p, p ∈ A ↔ p ∈ D ∧
    marked_sat_l(F,K,b,S,E,c,p)⟫ using pairs
  case total =>
    intro c _
    obtainₛ A,cut := ⟪p ∈ D | marked_sat_l(F,K,b,S,E,c,p)⟫ using pairs
    exact ⟨A,cut⟩
  case unique =>
    exact fun _ _ A B a b => Z.1.eq_of_same_members A B (fun p => (a p).trans (b p).symm)
  case bound => exact fun _ A _ h => (pq A).mpr (fun p e => ((h p).mp e).1)
  obtainₛ H,ran := ⟪ranₛ(f)⟫
  refine ⟨H,small_range Z (hw.isOrdinal kp) size fn.1 fn.2.1 ran,?_,?_⟩
  · intro p hp
    obtain_dep ⟨q,hq,qp,fix⟩ := good.1 p hp
    obtain_dep ⟨c,hc,mark⟩ := assign_code Z (st.rows q hq) (finite q hq) codes fix
    obtain_dep ⟨A,_,ca⟩ := fn.2.2 c hc
    exact ⟨q,hq,qp,A,(ran A).mpr ⟨c,ca⟩,(((read c A).mp ca).2 q).mpr ⟨hq,mark⟩⟩
  intro A ha
  obtain_dep ⟨c,ca⟩ := (ran A).mp ha
  have law := ((read c A).mp ca).2
  apply piece_of_directed Z hw st.order (fun p hp => ((law p).mp hp).1)
    ((law b).mpr ⟨st.base,fun _ _ ⟨u,_,hu⟩ => (empty u hu).elim⟩)
  intro p hp q hq
  obtain ⟨pd,mp⟩ := (law p).mp hp
  obtain ⟨qd,mq⟩ := (law q).mp hq
  obtain_dep ⟨r,rd,mr,rp,rq⟩ := good.2 c p pd mp q qd mq
  exact ⟨r,(law r).mpr ⟨rd,mr⟩,rp,rq⟩

variable {φ ψ : BinarySchema 1} {η₀ : Env M 0}
local_alias "stems" => successor (Definable.nameSchema (Stem.formula φ ψ))

/-- The length bound concerns this prefix, with the continuum computed
in the ground. No restriction is imposed on later stages. -/
theoremₛ sigma_stems (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Definable.Ordered.{u} (Stem.formula φ ψ)) (free : Stem.FreeSide.{u} φ)
    (hw : M.IsOmega w) (power : pow P w) (size : card α P)
    (it : Row_iteration_d pairs false w b stems η₀ δ F K)
    (hd : ent α D F) (hv : ent α V K) : Sigma_d pairs w D V := by
  obtain_dep ⟨S,words,count⟩ := ZF.fseq_countable_space_l pairs zf hw (CantorMass.refl Z w)
  obtain_dep ⟨E,labels⟩ := size
  exact centered_of_pieces Z hw power labels count (it.1.stages α D V hd hv) it.1.empty
    (it.2.1 α D hd) (pieces Z enum onto spec free hw words labels it hd hv)

end Centered
end InfinitaryCombinatorics.CountableSupport
