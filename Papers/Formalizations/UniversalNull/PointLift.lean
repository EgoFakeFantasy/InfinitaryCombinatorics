import Formalizations.UniversalNull.PrefixGroup

/-! Extract the representation argument used by the lane construction.
Only pointwise composition and order automorphisms are needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {ψ f₁ f₂ f₃ h₁ h₂ h₃ : M.Domain}
    {move : M.Domain → M.Domain → Prop}
    (hw : M.IsOmega w) (py : pow P w) (cart : prod X w P)
    (order : ∀ {f h}, move f h → M.IsSetBijectionFromTo pairs h D D ∧
      ∀ x y u v, ent x u h → ent y v h → (ent x y V ↔ ent u v V))
    (compose : ∀ {f₁ h₁ f₂ h₂ f₃ h₃}, move f₁ h₁ → move f₂ h₂ → move f₃ h₃ →
      (∀ k x l y, Point_d M f₃ k x l y ↔ ∃ i v, Point_d M f₁ k x i v ∧ Point_d M f₂ i v l y) →
      ∀ {x y u}, ent x y h₁ → ent y u h₂ → ent x u h₃)
    (lift : ∀ {n f}, M.mem n w → Pieces_d pairs w P X n f → ∃ h, move f h)

include cart in
theoremₛ point_right_unit (fp : Pieces_d pairs w P X n f) (gp : Pieces_d pairs w P X m g)
    (id : ∀ k x l y, Point_d M g k x l y → k = l ∧ x = y) :
    ∀ k x l y, Point_d M f k x l y ↔ ∃ i v, Point_d M f k x i v ∧ Point_d M g i v l y := by
  intro k x l y
  constructor
  · intro xy
    obtain ⟨_,_,hl,hy⟩ := point_domain Z cart fp xy
    obtain_dep ⟨i,_,v,_,yv⟩ := point_at Z cart gp hl hy
    obtain ⟨rfl,rfl⟩ := id l y i v yv
    exact ⟨l,y,xy,yv⟩
  rintro ⟨i,v,xv,vy⟩
  obtain ⟨rfl,rfl⟩ := id i v l y vy
  exact xv

include cart order compose

theoremₛ lift_identity (fp : Pieces_d pairs w P X n f) (one : move f h)
    (id : ∀ k x l y, Point_d M f k x l y → k = l ∧ x = y) (hx : M.mem x D) : ent x x h := by
  have bij := (order one).1
  obtain_dep ⟨y,hy,xy⟩ := bij.1.1.2.2 x hx
  obtain_dep ⟨u,_,yu⟩ := bij.1.1.2.2 y hy
  have xu := compose one one one (point_right_unit Z cart fp fp id) xy yu
  exact (bij.1.2 x y u xu yu).symm ▸ xy

include hw lift in
theoremₛ lift_unique (fp : Pieces_d pairs w P X m f) (one : move f h₁) (two : move f h₂) : h₁ = h₂ := by
  obtain_dep ⟨n,hn,g,p,id⟩ := identity_pieces Z hw P X
  obtain_dep ⟨u,unit⟩ := lift hn p
  have fix {x} (hx : M.mem x D) : ent x x u := lift_identity Z cart order compose p unit id hx
  have send {h₁ h₂} (a : move f h₁) (b : move f h₂) {x y} (xy : ent x y h₁) : ent x y h₂ :=
    compose a unit b (point_right_unit Z cart fp p id) xy (fix ((order a).1.1.1.output_mem_of_pairMember xy))
  exact (order one).1.1.1.1.1.eq_of_pairMember_iff Z.1
    (order two).1.1.1.1.1 (fun _ _ => ⟨send one two,send two one⟩)

include hw py in
theoremₛ lift_group (fam : Family_d pairs w P X F)
    (group : fn ψ F G ∧ (∀ h, M.mem h G ↔ ∃ f, ent f h ψ) ∧
      ∀ f h, ent f h ψ ↔ M.mem f F ∧ move f h) :
    ∃ U, Action_d pairs D V G U := by
  obtainₛ U,cut := ⟪x ∈ D | ∀ h ∈ G, entry_sat_l(x,x,h)⟫
  have useMap n (hn : M.mem n w) f (fp : Pieces_d pairs w P X n f) :
      ∃ h, M.mem h G ∧ move f h := by
    obtain_dep ⟨h,hh,fh⟩ := group.1.2.2 f ((fam f).mpr ⟨n,hn,fp⟩)
    exact ⟨h,hh,((group.2.2 f h).mp fh).2⟩
  have decode h (hh : M.mem h G) :
      ∃ f n, M.mem n w ∧ Pieces_d pairs w P X n f ∧ move f h := by
    obtain_dep ⟨f,fh⟩ := (group.2.1 h).mp hh
    obtain ⟨hf,rep⟩ := (group.2.2 f h).mp fh
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    exact ⟨f,n,hn,fp,rep⟩
  refine ⟨U,?_,?_,?_,?_,cut⟩
  · intro h hh
    obtain_dep ⟨_,_,_,_,act⟩ := decode h hh
    exact order act
  · intro x hx
    obtain_dep ⟨n,hn,f,fp,id⟩ := identity_pieces Z hw P X
    obtain_dep ⟨h,hh,unit⟩ := useMap n hn f fp
    exact ⟨h,hh,lift_identity Z cart order compose fp unit id hx⟩
  · rintro x y ⟨i,hi,xy⟩
    obtain_dep ⟨f,n,hn,fp,one⟩ := decode i hi
    obtain_dep ⟨g,gp,back⟩ := reverse_pieces Z fp
    obtain_dep ⟨j,hj,two⟩ := useMap n hn g gp
    obtain_dep ⟨m,hm,h,hp,comp⟩ := compose_pieces Z hw py cart hn hn fp gp
    obtain_dep ⟨k,_,three⟩ := useMap m hm h hp
    have id a b c d (p : Point_d M h a b c d) : a = c ∧ b = d := by
      obtain_dep ⟨r,t,br,td⟩ := (comp a b c d).mp p
      exact point_unique Z gp ((back r t a b).mpr br) td
    have hx := (order one).1.1.1.input_mem_of_pairMember xy
    have hy := (order one).1.1.1.output_mem_of_pairMember xy
    obtain_dep ⟨v,_,yv⟩ := (order two).1.1.1.2.2 y hy
    have xv : ent x v k := compose one two three comp xy yv
    have xx : ent x x k := lift_identity Z cart order compose hp three id hx
    exact ⟨j,hj,(order three).1.1.1.1.2 x v x xv xx ▸ yv⟩
  rintro x y v ⟨i,hi,xy⟩ ⟨j,hj,yv⟩
  obtain_dep ⟨f,n,hn,fp,one⟩ := decode i hi
  obtain_dep ⟨g,m,hm,gp,two⟩ := decode j hj
  obtain_dep ⟨r,hr,h,hp,comp⟩ := compose_pieces Z hw py cart hn hm fp gp
  obtain_dep ⟨k,hk,three⟩ := useMap r hr h hp
  exact ⟨k,hk,compose one two three comp xy yv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
