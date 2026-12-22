import Formalizations.UniversalNull.DiagonalHomeo

/-! A sampled point admits a total continuous decoder when finite output
prefixes separate each fixed input level. Missing prefixes are allowed.
All statements concern the internal Cantor space, including new branches. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}

section
variable (M : Structure.{u})
set_predicate Reflects_d / reflects_m (f m n) in M :=
  ⟪∀ x y u v, entry_sat_l(x,y,f) → entry_sat_l(u,v,f) →
    CantorMass.agree_sat_l(m,y,v) → CantorMass.agree_sat_l(n,x,u)⟫

set_predicate Separates_d / separates_m (w f) in M :=
  ⟪∀ n ∈ w, ∃ m ∈ w, Reflects_d(f,m,n)⟫

/-- Set bit i when a nonempty cylinder of possible readings about y
determines that bit to be 1. This also defines the decoder off the range. -/
set_predicate One_d / one_m (w f y i) in M :=
  ⟪∃ r ∈ w, (∃ x v, entry_sat_l(x,v,f) ∧ CantorMass.agree_sat_l(r,y,v)) ∧
    ∀ x v, entry_sat_l(x,v,f) → CantorMass.agree_sat_l(r,y,v) → i ∈ x⟫

set_predicate Decode_d / decode_m (w f y x) in M :=
  ⟪∀ i, i ∈ x ↔ i ∈ w ∧ One_d(w,f,y,i)⟫
end

include Z in
/-- No choice of least modulus is needed. If the deciding prefix was
longer than m, a matching sample lets us shorten it to m. -/
theoremₛ one_near (hw : M.IsOmega w) (hm : M.mem m w) (mod : Reflects_d M f m n)
    (hi : M.mem i n) (ab : Agree_d M m a b) (one : One_d M w f a i) :
    One_d M w f b i := by
  obtain_dep ⟨r,hr,⟨x,y,xy,ay⟩,all⟩ := one
  have short (ra : M.MemberSubset r m) : One_d M w f b i := by
    have ba := trim ra (flip ab)
    exact ⟨r,hr,⟨x,y,xy,link ba ay⟩,fun u v uv bv => all u v uv (link (flip ba) bv)⟩
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hr hm with eq | lt | gt
  · exact short (eq ▸ fun _ h => h)
  · exact short (((hw.isOrdinal kp).mem hm).transitive.memberSubset lt)
  have am := trim (((hw.isOrdinal kp).mem hr).transitive.memberSubset gt) ay
  refine ⟨m,hm,⟨x,y,xy,link (flip ab) am⟩,?_⟩
  intro u v uv bv
  exact (mod x y u v xy uv (link (flip am) (link ab bv)) i hi).mp (all x y xy ay)

theoremₛ decoder (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (fn : M.IsSetFunctionFromTo pairs f P P) (inv : Separates_d M w f) :
    ∃ g, M.IsSetFunctionFromTo pairs g P P ∧ Uniform_d M w g ∧
      ∀ x y, ent x y f → ent y x g := by
  obtainₛ g,gn,read := ⟪y ∈ P ↦ x ∈ P | decode_sat_l(w,f,y,x)⟫ using pairs
  case total =>
    intro y _
    obtainₛ x,r := ⟪i ∈ w | one_sat_l(w,f,y,i)⟫
    exact ⟨x,r⟩
  case unique => exact fun _ _ _ _ h k => Z.1.eq_of_same_members _ _ fun i => (h i).trans (k i).symm
  case bound => exact fun _ x _ h => (py x).mpr fun i hi => ((h i).mp hi).1
  refine ⟨g,gn,?_,?_⟩
  · intro n hn
    obtain_dep ⟨m,hm,mod⟩ := inv n hn
    refine ⟨m,hm,?_⟩
    intro a x b y ax by' ab i hi
    rw [((read a x).mp ax).2 i,((read b y).mp by').2 i]
    exact and_congr_right fun _ =>
      ⟨one_near Z hw hm mod hi ab,one_near Z hw hm mod hi (flip ab)⟩
  intro x y xy
  refine (read y x).mpr ⟨fn.output_mem_of_pairMember xy,?_⟩
  intro i
  constructor
  · intro ix
    have hi := (py x).mp (fn.input_mem_of_pairMember xy) i ix
    obtain_dep ⟨n,s,hn⟩ := hw.1.2 i hi
    obtain_dep ⟨m,hm,mod⟩ := inv n hn
    exact ⟨hi,m,hm,⟨x,y,xy,fun _ _ => Iff.rfl⟩,
      fun u v uv yv => (mod x y u v xy uv yv i s.predecessor_mem).mp ix⟩
  rintro ⟨_,r,_,_,all⟩
  exact all x y xy (fun _ _ => Iff.rfl)

/-- A separating modulus survives reinterpreting the graph on new points. -/
theoremₛ separates_extension (inv : Separates_d M w f) (ext : Extends_d M w P f g) :
    Separates_d M w g := by
  intro n hn
  obtain_dep ⟨m,hm,mod⟩ := inv n hn
  refine ⟨m,hm,?_⟩
  intro x y u v xy uv yv
  obtain_dep ⟨a,b,ab,xa,yb⟩ := ((ext x y).mp xy).2.2 n hn m hm
  obtain_dep ⟨c,d,cd,uc,vd⟩ := ((ext u v).mp uv).2.2 n hn m hm
  exact link xa (link (mod a b c d ab cd (link (flip yb) (link yv vd))) (flip uc))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
