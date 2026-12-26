import MorassTwoAgreement
import MorassTwoStatement

/-! # Bounded pieces in the object language

Only rows strictly before the upper and lower endpoints occur in the
piece conditions. A common refinement can be taken above any earlier
stage. The same three components work after every restriction.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Vertical_d.cut (v : Vertical_d D a f g p) (o : M.IsOrdinal a) (l : Le_d x a) :
    Vertical_d D x f g p :=
  ⟨fun _ _ _ m => v.1 _ _ _ (m.trans l o),
    fun _ _ _ _ _ m => v.2.1 _ _ _ _ _ (m.trans l o),
    fun _ _ _ _ _ _ _ m => v.2.2 _ _ _ _ _ _ _ (m.trans l o)⟩

theoremₛ Stages_d.mixed_above (s : Stages_d D U H) (Z : M.Models ZF) (ord : M.IsOrdinal H)
    (kH : M.mem k H) (lim : M.IsLimitOrdinal k) (ok : M.mem o k)
    (x : Cell_d U i a A) (y : Cell_d U j b B) (hf : Leg_d U i k f) (hg : Leg_d U j k g) :
    ∃ r, M.mem r k ∧ M.mem i r ∧ M.mem j r ∧ M.mem o r ∧
      ∃ t p q, Leg_d U r k t ∧ Leg_d U i r p ∧ Leg_d U j r q ∧
        Vertical_d D a p t f ∧ Vertical_d D b q t g := by
  obtain ⟨l,lk,il,jl,u,h,w,lu,ih,jw,e,v⟩ := s.mixed Z ord kH lim x y hf hg
  by_cases ol : M.mem o l
  · exact ⟨l,lk,il,jl,ol,u,h,w,lu,ih,jw,e,v⟩
  obtain ⟨r,rk,ro⟩ := lim.2.2 o ok
  have lr : M.mem l r := by
    rcases lim.1.compare_eq_l Z.1 lk ok with rfl|lo|le
    · exact ro
    · exact (lim.1.mem rk).transitive _ ro _ lo
    exact (ol le).elim
  have lH := ord.transitive _ kH _ lk
  have rH := ord.transitive _ kH _ rk
  obtain ⟨d,E,z⟩ := s.1.cell lH
  obtain ⟨m,F,c⟩ := s.1.cell rH
  obtain ⟨n,G,d'⟩ := s.1.cell kH
  have row := s.row rH c
  obtain ⟨u',t,ls,rt,eu⟩ := ((s.row kH d').triple lr rk z).2 _ lu
  obtain ⟨p,ip,ep⟩ := (row.triple il lr x).1 _ _ ih ls
  obtain ⟨q,jq,eq⟩ := (row.triple jl lr y).1 _ _ jw ls
  have iH := ord.transitive _ lH _ il
  have jH := ord.transitive _ lH _ jl
  exact ⟨r,rk,ip.1,jq.1,ro,t,p,q,rt,ip,jq,
    ep.assoc eu e ((s.row lH z).map x ih) (row.map z ls) (row.map x ip) (s.ord iH x),
    eq.assoc eu v ((s.row lH z).map y jw) (row.map z ls) (row.map y jq) (s.ord jH y)⟩

/-- The relation V may code maps with arbitrary entries off the indicated
truncation. All tests below depend only on the actual source keys. -/
set_predicate Piece_d / morassTwoPiece_m (D U V θ i x y p) in M :=
  ⟪y ∈ θ ∧ (∃ a A, Cell_d(U,i,a,A) ∧ x ∈ a) ∧
    rd_entry0_sat_l(i,p,V) ∧ Embedding_d(D,x,y,p)⟫

set_predicate Fits_d / morassTwoFits_m (D x a p r f) in M :=
  ⟪(∃ u, Le_d(u,a) ∧ Level_d(f,x,u)) ∧ Vertical_d(D,x,f,r,p)⟫

set_predicate DirectedPieces_d / morassTwoDirectedPieces_m (D U V κ θ) in M :=
  ⟪∀ i ∈ κ, ∀ j ∈ κ, ∀ o ∈ κ, ∀ x y z d p q, Piece_d(D,U,V,θ,i,x,y,p) →
    Piece_d(D,U,V,θ,j,z,d,q) → ∃ k ∈ κ, i ∈ k ∧ j ∈ k ∧ o ∈ k ∧
      ∃ a b r f g, Piece_d(D,U,V,θ,k,a,b,r) ∧ Leg_d(U,i,k,f) ∧ Leg_d(U,j,k,g) ∧
        Fits_d(D,x,a,p,r,f) ∧ Fits_d(D,z,a,q,r,g)⟫

set_predicate PieceUnion_d / morassTwoPieceUnion_m (D U V κ θ) in M :=
  ⟪(∀ y ∈ θ, ∃ i ∈ κ, ∃ x p, Piece_d(D,U,V,θ,i,x,y,p)) ∧
    (∀ y ∈ θ, ∀ v, Label_d(D,y,v) → ∃ i ∈ κ, ∃ x p u,
      Piece_d(D,U,V,θ,i,x,y,p) ∧ Label_d(D,x,u) ∧ Point_d(p,x,u,v)) ∧
    ∀ y ∈ θ, ∀ v t, Leg_d(D,v,y,t) → ∃ i ∈ κ, ∃ x p u e,
      Piece_d(D,U,V,θ,i,x,y,p) ∧ Leg_d(D,u,x,e) ∧ Level_d(p,u,v) ∧ Image_d(p,u,x,e,t)⟫

set_predicate Atlas_d / morassTwoAtlas_m (D U V κ θ) in M :=
  ⟪Stages_d(D,U,κ) ∧ DirectedPieces_d(D,U,V,κ,θ) ∧ PieceUnion_d(D,U,V,κ,θ)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Proper_d / morassTwoProper_m (D U V κ θ) in M using I :=
  ⟪Atlas_d(D,U,V,κ,θ) ∧ Low_d(κ,U) ∧ ∀ j ∈ κ, Light_d(κ,U,j)⟫

structure FinalRow (Z : M.Models ZF) (D U V H κ θ : M.Domain) : Prop where
  stages : Stages_d D U H
  ord : M.IsOrdinal H
  mem : M.mem κ H
  lim : M.IsLimitOrdinal κ
  cell : Cell_d U κ θ V

namespace FinalRow
variable (endRow : FinalRow Z D U V H κ θ)
include endRow

theoremₛ piece (c : Cell_d U i a A) (h : Leg_d U i κ f) (l : M.mem x a)
    (m : Level_d f x y) : Piece_d D U V θ i x y f := by
  have s := endRow.stages
  have e := (s.row endRow.mem endRow.cell).map c h
  obtain ⟨q,_,_,b,r⟩ := h
  obtain ⟨rfl,rfl⟩ := s.1.eq endRow.mem b endRow.cell
  exact ⟨e.lt l m,⟨a,A,c,l⟩,r,e.cut (s.ord (endRow.ord.transitive _ endRow.mem _ q) c) (.inr l) m⟩

theoremₛ strict (c : Cell_d U i a A) (h : Leg_d U i κ f)
    (l : Le_d x a) (m : Level_d f x y) (r : M.mem y θ) : M.mem x a := by
  rcases l with rfl|l
  · have e := (endRow.stages.row endRow.mem endRow.cell).map c h
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ (e.level_eq (.inl rfl) m e.2.1.1 ▸ r)).elim
  exact l

theoremₛ union : PieceUnion_d D U V κ θ := by
  have row := (endRow.stages.row endRow.mem endRow.cell).limit endRow.lim
  refine ⟨?_,?_,?_⟩
  · intro y h
    obtain ⟨i,m,_,_,f,c,t,x,l,s⟩ := row.2.1 y h
    exact ⟨i,m,x,f,endRow.piece c t l s⟩
  · intro y h v lab
    obtain ⟨i,m,_,_,f,x,u,c,t,l,p,s,e⟩ := row.2.2.1 y v (.inr h) lab
    exact ⟨i,m,x,f,u,endRow.piece c t (endRow.strict c t l s h) s,p,e⟩
  intro y h v t leg
  obtain ⟨i,m,_,_,f,u,x,e,c,g,l,p,hv,s,w⟩ := row.2.2.2 v y t (.inr h) leg
  exact ⟨i,m,x,f,u,e,endRow.piece c g (endRow.strict c g l s h) s,p,hv,w⟩

theoremₛ directed : DirectedPieces_d D U V κ θ := by
  intro i ik j jk o ok x y z d p q hp hq
  obtain ⟨a,A,ci,xa⟩ := hp.2.1
  obtain ⟨b,B,cj,zb⟩ := hq.2.1
  have pi : Leg_d U i κ p := ⟨ik,_,_,endRow.cell,hp.2.2.1⟩
  have qj : Leg_d U j κ q := ⟨jk,_,_,endRow.cell,hq.2.2.1⟩
  have s := endRow.stages
  have oH := endRow.ord
  have kH := endRow.mem
  obtain ⟨k,m,_,_,u,r,f,g,v,if',jg,e,t⟩ :=
    s.mixed_above Z oH kH endRow.lim ok ci cj pi qj
  have l := oH.transitive _ kH _ m
  obtain ⟨c,C,ck⟩ := s.1.cell l
  have row := s.row l ck
  have fi := row.map ci if'
  have gj := row.map cj jg
  have rk := (s.row kH endRow.cell).map ck v
  obtain ⟨x',_,xv,_⟩ := fi.fn.level (.inr xa)
  obtain ⟨z',_,zw,_⟩ := gj.fn.level (.inr zb)
  have xc := fi.lt xa xv
  have zc := gj.lt zb zw
  have both : ∃ h, M.mem h c ∧ Le_d x' h ∧ Le_d z' h := by
    rcases (s.ord l ck).compare_eq_l Z.1 xc zc with eq|lt|lt
    · exact ⟨_,zc,.inl eq,.inl rfl⟩
    · exact ⟨_,zc,.inr lt,.inl rfl⟩
    exact ⟨_,xc,.inl rfl,.inr lt⟩
  obtain ⟨h,hc,xh,zh⟩ := both
  obtain ⟨w,_,wh,_⟩ := rk.fn.level (.inr hc)
  exact ⟨k,m,if'.1,jg.1,u,h,w,r,f,g,endRow.piece ck v hc wh,if',jg,
    ⟨⟨_,xh,xv⟩,e.cut (s.ord (oH.transitive _ kH _ ik) ci) (.inr xa)⟩,
    ⟨_,zh,zw⟩,t.cut (s.ord (oH.transitive _ kH _ jk) cj) (.inr zb)⟩

theoremₛ atlas : Atlas_d D U V κ θ := by
  have s := endRow.stages
  have sub := endRow.ord.transitive _ endRow.mem
  exact ⟨⟨⟨fun _ m => s.1.1 _ (sub _ m),fun _ m => s.1.2 _ (sub _ m)⟩,
    fun _ m => s.2 _ (sub _ m)⟩,endRow.directed,endRow.union⟩

end FinalRow

theoremₛ Upper_d.proper (p : Upper_d (pairs Z) κ θ D U) (lim : M.IsLimitOrdinal κ) :
    ∃ V, Proper_d (pairs Z) D U V κ θ := by
  obtain ⟨⟨H,h,s⟩,low,small,V,c⟩ := p
  have e : FinalRow Z D U V H κ θ :=
    ⟨s,KP.successor_isOrdinal (ZF.modelsKP Z) lim.1 h,h.predecessor_mem,lim,c⟩
  exact ⟨V,e.atlas,low,small⟩

set_predicate Restricted_d / morassTwoRestricted_m () in M :=
  ⟪∀ D U V H κ θ, Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → κ ∈ H →
    Formula.satisfies_isLimitOrdinal_iff(κ) → Cell_d(U,κ,θ,V) → Atlas_d(D,U,V,κ,θ)⟫

def restricted : Sentence := ⟨morassTwoRestricted_m,morassTwoRestricted_m_freeClosed⟩

theoremₛ restricted_models (Z : M.Models ZF) : M.SatisfiesSentence restricted := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRestricted_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D U V H κ θ o s h l c
  exact (show FinalRow Z D U V H κ θ from ⟨s,o,h,l,c⟩).atlas

theoremₛ restricted_derives : Derives ZF restricted :=
  of_models .extensionality fun _ => restricted_models

end InfinitaryCombinatorics.Jensen.MorassTwo
