
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩

example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) (hp : P) : R := by
  have hq : Q := hpq hp
  have hr : R := hqr hq
  exact hr

example
    (f : α → β)
    (g : β → γ)
    (hf : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂)
    (hg : ∀ y₁ y₂, g y₁ = g y₂ → y₁ = y₂) :
    ∀ x₁ x₂, g (f x₁) = g (f x₂) → x₁ = x₂ := by
  intro (x1 : α) (x2 : α) (h : g (f x1) = g (f x2))
  apply hf x1 x2
  apply hg (f x1) (f x2)
  exact h


example
    (α β : Type)
    (P : α → Prop)
    (Q : β → Prop)
    (a : α)
    (b : β)
    (h1: P a)
    (h2: Q b)
    : Q b ∧ P a := by
    exact ⟨h2, h1⟩

example
  (P Q : Prop)
  (h : P ∨ Q)
  : Q ∨ P := by
  cases h with
  | inl hp =>
      right
      exact hp
  | inr hq =>
      left
      exact hq
