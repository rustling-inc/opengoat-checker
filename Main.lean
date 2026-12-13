import Mathlib

theorem OG.S40142b1fc6a0f85f5705b8aa17a50820 : ∀ a b c d e f g h i j x z : ℤ, let T := fun y : ℤ => a + b*x*c + d*y*e + f*z*g + b*x*h*y*e + b*x*i*z*g + d*y*j*z*g + b*x*h*y*j*z*g; T 1 - T (-1) = 2*(d+b*x*h)*(e+j*z*g) := by
  intro a b c d e f g h i j x z T
  unfold T
  ring
