import VerticalSupports

/-! Reading a forced map between ground sets without a separate density hypothesis. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Mapping_d / mapping_m (N W g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,N,W)⟫

noncomputable def mapBody : Formula 1 3 := mapping_m (.bound 1) (.bound 2) .newest
theorem mapClosed : mapBody.FreeClosed := mapping_m_freeClosed _ _ _ rfl rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] mapClosed in
set_predicate MapCheck_d / mapCheck_m (B R b A T t) in M
    using (3 : Nat), mapBody, mapClosed satisfies mapCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[t,A,T],B,R,B,b,T)⟫

theoremₛ mapCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (B R b A T t : Term n) :
    Formula.satisfies ρ (mapCheck_m B R b A T t) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) mapBody
        (top_env_l (A.eval ρ) (T.eval ρ) (t.eval ρ)) (b.eval ρ) := by
  simp only [mapCheck_read_l M hE,MapCheck_d]
  apply forces_env_l hE mapBody mapClosed
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))

variable (M : Structure.{u}) in
set_predicate MapReader_d / mapReader_m (Y L i b D V f N) in M :=
  ⟪∃ U ∈ Y, ∃ H K B R r, Cell_d(L,U,H,K) ∧ entry_sat_l(i,B,H) ∧ entry_sat_l(i,R,K) ∧
    name_sat_l(B,r) ∧ ∀ p ∈ D, ∀ W c d, check_sat_l(b,N,c) → check_sat_l(b,W,d) →
      mapCheck_sat_l(D,V,p,c,d,f) → eq_force_sat_l(D,V,D,p,f,r)⟫

variable (mat : Grid_d pairs w b δ X L) (crown : Cell_d M L S F G) (cover : Cover_d M S X Y)
include mat crown cover
variable (hd : ent i D F) (hv : ent i V G)
variable (directed : Direct_d M Y L F G i) (nf : Name_d M D f)
include hd hv directed nf

/-- Uniformly read a map into any ground set. Neither the
codomain nor the forcing condition enters the choice of row. -/
theoremₛ uniform_maps (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ot : ord θ) (dir : Directed_d pairs θ Y)
    (cc : ChainAt_d pairs θ D V) (size : Short_d pairs θ N) : MapReader_d M Y L i b D V f N := by
  obtain_dep ⟨U,hu,H,K,B,R,r,cell,hb,hr,table,rep⟩ :=
    uniform_copy Z mat crown cover hd hv ot dir cc size (f := f)
  have sys := ((mat.2.2.1 U H K).mp cell).2.1
  have lo := sys.stages i B R hb hr
  have hi := ((mat.2.2.1 S F G).mp crown).2.1.stages i D V hd hv
  have sub := mat.2.2.2 U S H K F G cell crown (cover.2.2.1 U hu)
    i ((sys.conditions.2.2 i).mpr ⟨B,hb⟩) B R D V hb hr hd hv
  have nr := incl_name sub.1 table.1
  refine ⟨U,hu,H,K,B,R,r,cell,hb,hr,table.1,?_⟩
  intro p hp W c d cn cw force
  apply test_regular Z enum onto hi.order (regular_eq_l hi.order zf nf nr) hp
  intro G gen gp
  have gb := gen.upward p b gp hi.base (hi.top p hp)
  obtain_dep ⟨e,chk,full,_⟩ := check_map_l hi.order zf gen gb
  obtain_dep ⟨ι,inc⟩ := model Z lo.order hi.order sub gen
  let E := extension_l M zf D V D G
  have C := preserves_zfc_l hi.order Z gen
  let J := kpair_interpretation_l E C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  obtain_dep ⟨g,vf⟩ := name_value_l (R := V) (z := D) (U := G) nf
  have sat := (forcing_closed_truth_l zf hi.order gen mapBody mapClosed
    (top_env_l c d f) (top_env_l (M := E) (e N) (e W) g)
    (Fin.cases vf (Fin.cases (chk N c cn) (Fin.cases (chk W d cw)
      (fun j => Fin.elim0 j))))).mp ⟨p,gp,force⟩
  have fn := (mapping_sat_l J C.1 (top_env_l (M := E) (e N) (e W) g)
    (.bound 1) (.bound 2) .newest).mp sat
  have vr : Qval_d M D V D G r g := by
    refine copy_value Z lo hi gen inc chk vf sub full fn.1 fn.2.1 table ?_
    intro n hn
    obtain_dep ⟨y,yw,ny⟩ := fn.2.2 (e n) ((full N _).mpr ⟨n,hn,rfl⟩)
    obtain_dep ⟨z,_,rfl⟩ := (full W _).mp yw
    obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hi.base n
    obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf lo.base z
    obtain_dep ⟨q,gq,val⟩ := (rel_force_truth_l hi.order zf gen (chk _ _ ca) (chk _ _ cs) vf).mpr ny
    have access : Access_d M Y L i b D V f n q := ⟨U,hu,H,K,B,R,s,cell,hb,hr,ns,a,ca,val⟩
    obtain_dep ⟨v,gv,vote⟩ := vote_in_filter Z mat crown cover hd hv directed nf gen (rep n hn) gq access
    exact ⟨v,gv,vote_at Z mat vote (fun _ h => h) cell hb hr⟩
  exact (qval_eq_l hi.order zf gen vf vr).mpr rfl

end Matrix
end InfinitaryCombinatorics.CountableSupport
