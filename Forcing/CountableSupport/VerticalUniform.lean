import VerticalTag

/-! One lower-row name across every condition that forces a function with accessible values. -/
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
set_predicate Graph_d / graph_m (N f) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(f) ∧ Formula.satisfies_isDomain_iff(N,f)⟫

noncomputable def graphBody : Formula 1 2 := graph_m .newest (.bound 1)
theorem graphClosed : graphBody.FreeClosed := graph_m_freeClosed _ _ rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] graphClosed in
set_predicate GraphCheck_d / graphCheck_m (D V p c f) in M
    using (2 : Nat), graphBody, graphClosed satisfies graphCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[c,f],D,V,D,p,f)⟫

theoremₛ graphCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (D V p c f : Term n) :
    Formula.satisfies ρ (graphCheck_m D V p c f) ↔
      Forces_d M (D.eval ρ) (V.eval ρ) (D.eval ρ) graphBody
        (ord_env_l M (c.eval ρ) (f.eval ρ)) (p.eval ρ) := by
  simp only [graphCheck_read_l M hE,GraphCheck_d]
  apply forces_env_l hE graphBody graphClosed
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))

section
variable (M : Structure.{u})

/-- The choice of U and of the copied name precedes the choice
of condition and generic filter. -/
set_predicate Reader_d / reader_m (Y L i b D V f N) in M :=
  ⟪∃ U ∈ Y, ∃ H K B R r, Cell_d(L,U,H,K) ∧ entry_sat_l(i,B,H) ∧ entry_sat_l(i,R,K) ∧
    name_sat_l(B,r) ∧ ∀ p ∈ D, ∀ c, check_sat_l(b,N,c) →
      graphCheck_sat_l(D,V,p,c,f) → Takes_d(Y,L,i,b,D,V,f,N,p) →
      eq_force_sat_l(D,V,D,p,f,r)⟫
end

variable (mat : Grid_d pairs w b δ X L) (crown : Cell_d M L S F G) (cover : Cover_d M S X Y)
include mat crown cover
variable (hd : ent i D F) (hv : ent i V G)
variable (directed : Direct_d M Y L F G i) (nf : Name_d M D f)
include hd hv directed nf

omit directed nf in
/-- The antichain construction determines both the row and the
graph before any truth lemma is applied. -/
theoremₛ uniform_copy (ot : ord θ) (dir : Directed_d pairs θ Y)
    (cc : ChainAt_d pairs θ D V) (size : Short_d pairs θ N) :
    ∃ U, M.mem U Y ∧ ∃ H K B R r, Cell_d M L U H K ∧ ent i B H ∧ ent i R K ∧
      Copy_d M b D V f B N r ∧ ∀ n, M.mem n N → Reps_d M Y L i b D V f n U := by
  have row := ((mat.2.2.1 S F G).mp crown).2.1.stages i D V hd hv
  obtain_dep ⟨U,hu,rep⟩ := common_row Z mat cover ot dir row.order cc size i f
  obtain_dep ⟨H,K,cell⟩ := (mat.2.1 U (cover.2.1 U hu)).2
  have sys := ((mat.2.2.1 U H K).mp cell).2.1
  have hi := (((mat.2.2.1 S F G).mp crown).2.1.conditions.2.2 i).mpr ⟨D,hd⟩
  obtain_dep ⟨B,hb⟩ := (sys.conditions.2.2 i).mp hi
  obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 i).mp hi
  obtain_dep ⟨r,table⟩ := copy Z (sys.stages i B R hb hr).base D V f N
  exact ⟨U,hu,H,K,B,R,r,cell,hb,hr,table,rep⟩

theoremₛ uniform_forces (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ot : ord θ) (dir : Directed_d pairs θ Y)
    (cc : ChainAt_d pairs θ D V) (size : Short_d pairs θ N) : Reader_d M Y L i b D V f N := by
  obtain_dep ⟨U,hu,H,K,B,R,r,cell,hb,hr,table,rep⟩ :=
    uniform_copy Z mat crown cover hd hv ot dir cc size (f := f)
  have sys := ((mat.2.2.1 U H K).mp cell).2.1
  have lo := sys.stages i B R hb hr
  have hi := ((mat.2.2.1 S F G).mp crown).2.1.stages i D V hd hv
  have sub := mat.2.2.2 U S H K F G cell crown (cover.2.2.1 U hu)
    i ((sys.conditions.2.2 i).mpr ⟨B,hb⟩) B R D V hb hr hd hv
  have nr := incl_name sub.1 table.1
  refine ⟨U,hu,H,K,B,R,r,cell,hb,hr,table.1,?_⟩
  intro p hp c cn graph takes
  apply test_regular Z enum onto hi.order (regular_eq_l hi.order zf nf nr) hp
  intro G gen gp
  have gb := gen.upward p b gp hi.base (hi.top p hp)
  obtain_dep ⟨e,chk,full,_⟩ := check_map_l hi.order zf gen gb
  obtain_dep ⟨ι,inc⟩ := model Z lo.order hi.order sub gen
  let E := extension_l M zf D V D G
  have C := preserves_zfc_l hi.order Z gen
  let J := kpair_interpretation_l E C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  obtain_dep ⟨g,vf⟩ := name_value_l (R := V) (z := D) (U := G) nf
  have sat := (forcing_closed_truth_l zf hi.order gen graphBody graphClosed
    (ord_env_l M c f) (ord_env_l E (e N) g)
    (Fin.cases (chk N c cn) (Fin.cases vf (fun j => Fin.elim0 j)))).mp ⟨p,gp,graph⟩
  obtain ⟨fn,dom⟩ := (graph_sat_l J C.1 (ord_env_l E (e N) g) .newest (.bound 1)).mp sat
  have vr : Qval_d M D V D G r g := by
    refine copy_value Z lo hi gen inc chk vf sub full fn dom table ?_
    intro n hn
    obtain_dep ⟨q,gq,access⟩ := access_in_filter Z gen gp takes hn
    obtain_dep ⟨a,ga,vote⟩ := vote_in_filter Z mat crown cover hd hv directed nf gen (rep n hn) gq access
    exact ⟨a,ga,vote_at Z mat vote (fun _ h => h) cell hb hr⟩
  exact (qval_eq_l hi.order zf gen vf vr).mpr rfl

end Matrix
end InfinitaryCombinatorics.CountableSupport
